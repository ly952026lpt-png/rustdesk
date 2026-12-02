//! Forward error correction for the KCP packets of a UDP session.
//!
//! KCP repairs a lost packet a round trip later, and the ordered stream above it waits for that.
//! Here the packets KCP sends at one time are followed by Reed-Solomon parity, as much as the
//! loss the peer reports calls for and none while it reports none, so most losses are repaired
//! on arrival.
//!
//! Only a peer that has said hello is sent anything but plain KCP packets, and a hello is shorter
//! than a KCP header, which `kcp_io` has always dropped: a build without this module never has
//! to make sense of one of these packets.

use std::{
    collections::VecDeque,
    sync::OnceLock,
    time::{Duration, Instant},
};

pub const TICK: Duration = Duration::from_millis(100);
/// The most bytes a datagram here is longer than the largest KCP packet it is made from.
pub const OVERHEAD: usize = PARITY_HEADER + SHARD_HEADER;
/// As many packets as are worth taking in one go: more would not make better groups.
pub const MAX_BURST: usize = 4 * MAX_DATA;

// A KCP packet starts with its conversation number, which is drawn at random: one connection
// in 2^32 looks like these packets and is not set up, and the caller connects another way.
const MAGIC: [u8; 4] = [0xf5, 0xec, 0x55, 0x01];
const HELLO: u8 = 0;
const DATA: u8 = 1;
const PARITY: u8 = 2;
const REPORT: u8 = 3;
const PARITY_HEADER: usize = 11;
// Length and checksum of the packet, in front of it inside what the parity covers.
const SHARD_HEADER: usize = 6;
const PROTECTED: u8 = 0x80;
const MAX_DATA: usize = 64;
const MAX_PARITY: usize = 24;
const MIN_LOSS: f32 = 0.002;
// A longer run of lost packets is an outage, which parity is not for.
const MAX_RUN: u32 = 16;
const HELLO_INTERVAL: Duration = Duration::from_millis(500);
const HELLO_TRIES: u32 = 10;
const REPORT_INTERVAL: Duration = Duration::from_millis(500);
const KEPT_GROUPS: usize = 32;

struct Group {
    start: u32,
    data: Vec<Option<Vec<u8>>>,
    parity: Vec<(u8, Vec<u8>)>,
    k: usize,
    done: bool,
}

pub struct Fec {
    peer: bool,
    hellos: u32,
    hello_at: Instant,
    seq: u32,
    loss: f32,
    // How many packets in a row the peer has seen go missing: the loss rate does not tell.
    run: f32,
    groups: VecDeque<Group>,
    // The highest packet number seen, and the one the last report counted up to.
    seen: Option<(u32, u32)>,
    got: u32,
    longest_run: u32,
    report_at: Instant,
}

impl Fec {
    pub fn new(now: Instant) -> Self {
        Self {
            peer: false,
            hellos: 0,
            hello_at: now,
            seq: 0,
            loss: 0.0,
            run: 0.0,
            groups: VecDeque::new(),
            seen: None,
            got: 0,
            longest_run: 0,
            report_at: now + REPORT_INTERVAL,
        }
    }

    /// What to put on the wire for the KCP packets that are ready to go at one time.
    pub fn send<P: AsRef<[u8]>>(&mut self, burst: &[P], out: &mut Vec<Vec<u8>>) {
        if !self.peer {
            out.extend(burst.iter().map(|packet| packet.as_ref().to_vec()));
            return;
        }
        let protect = self.loss >= MIN_LOSS;
        // Groups of one size: the parity a group needs grows slower than the group.
        let groups = burst.len().div_ceil(MAX_DATA).max(1);
        for group in burst.chunks(burst.len().div_ceil(groups).max(1)) {
            let start = self.seq;
            for (index, packet) in group.iter().enumerate() {
                let flag = if protect { PROTECTED } else { 0 };
                let mut datagram = Vec::with_capacity(MAGIC.len() + 6 + packet.as_ref().len());
                datagram.extend_from_slice(&MAGIC);
                datagram.push(DATA);
                datagram.extend_from_slice(&self.seq.to_le_bytes());
                datagram.push(index as u8 | flag);
                datagram.extend_from_slice(packet.as_ref());
                out.push(datagram);
                self.seq = self.seq.wrapping_add(1);
            }
            if !protect {
                continue;
            }
            let shards: Vec<Vec<u8>> = group.iter().map(|packet| shard(packet.as_ref())).collect();
            let (k, len) = (shards.len(), shards.iter().map(Vec::len).max().unwrap_or(0));
            for i in 0..parity_count(k, self.loss, self.run as usize) {
                let mut datagram = Vec::with_capacity(PARITY_HEADER + len);
                datagram.extend_from_slice(&MAGIC);
                datagram.push(PARITY);
                datagram.extend_from_slice(&start.to_le_bytes());
                datagram.push(k as u8);
                datagram.push(i as u8);
                datagram.resize(PARITY_HEADER + len, 0);
                for (j, shard) in shards.iter().enumerate() {
                    mul_add(&mut datagram[PARITY_HEADER..], shard, coefficient(k, i, j));
                }
                out.push(datagram);
            }
        }
    }

    /// The KCP packets a datagram carries or completes go to `packets`, any answer to `out`.
    pub fn recv(&mut self, datagram: &[u8], packets: &mut Vec<Vec<u8>>, out: &mut Vec<Vec<u8>>) {
        let Some(body) = datagram.strip_prefix(&MAGIC) else {
            packets.push(datagram.to_vec());
            return;
        };
        let Some((kind, body)) = body.split_first() else {
            return;
        };
        match *kind {
            HELLO => {
                if body.first() == Some(&0) {
                    out.push(hello(true));
                }
                self.peer = true;
            }
            DATA if body.len() > 5 => {
                self.peer = true;
                let seq = u32::from_le_bytes([body[0], body[1], body[2], body[3]]);
                let (index, packet) = (body[4], &body[5..]);
                self.count(seq);
                packets.push(packet.to_vec());
                let slot = (index & !PROTECTED) as usize;
                if index & PROTECTED != 0 && slot < MAX_DATA {
                    let group = self.group_at(seq.wrapping_sub(slot as u32));
                    if !group.done && group.data[slot].is_none() {
                        group.data[slot] = Some(shard(packet));
                        recover(group, packets);
                    }
                }
            }
            PARITY if body.len() > 6 + SHARD_HEADER => {
                self.peer = true;
                let start = u32::from_le_bytes([body[0], body[1], body[2], body[3]]);
                let (k, i) = (body[4] as usize, body[5]);
                if (1..=MAX_DATA).contains(&k) && (i as usize) < MAX_PARITY {
                    let group = self.group_at(start);
                    if !group.done && group.parity.iter().all(|(seen, _)| *seen != i) {
                        group.k = k;
                        group.parity.push((i, body[6..].to_vec()));
                        recover(group, packets);
                    }
                }
            }
            REPORT if body.len() == 7 => {
                let expected = u32::from_le_bytes([body[0], body[1], body[2], body[3]]) as f32;
                let lost = u16::from_le_bytes([body[4], body[5]]) as f32;
                let run = body[6] as f32;
                if expected >= 1.0 {
                    let sample = (lost / expected).min(1.0);
                    // A few packets say little about the loss rate, so they move it little.
                    let gain = if sample > self.loss {
                        (expected / 200.0).min(1.0)
                    } else {
                        0.1
                    };
                    self.loss += (sample - self.loss) * gain;
                    self.run = run.max(self.run + (run - self.run) * 0.1);
                }
            }
            _ => {}
        }
    }

    /// The hello and the loss report, when they are due.
    pub fn poll(&mut self, now: Instant, out: &mut Vec<Vec<u8>>) {
        if !self.peer && self.hellos < HELLO_TRIES && now >= self.hello_at {
            self.hellos += 1;
            self.hello_at = now + HELLO_INTERVAL;
            out.push(hello(false));
        }
        if now >= self.report_at {
            self.report_at = now + REPORT_INTERVAL;
            if let Some((highest, reported)) = self.seen.filter(|_| self.got > 0) {
                let expected = highest.wrapping_sub(reported);
                let lost = expected.saturating_sub(self.got).min(u16::MAX as u32) as u16;
                let mut datagram = Vec::with_capacity(MAGIC.len() + 8);
                datagram.extend_from_slice(&MAGIC);
                datagram.push(REPORT);
                datagram.extend_from_slice(&expected.to_le_bytes());
                datagram.extend_from_slice(&lost.to_le_bytes());
                datagram.push(self.longest_run as u8);
                out.push(datagram);
                self.seen = Some((highest, highest));
                self.got = 0;
                self.longest_run = 0;
            }
        }
    }

    fn count(&mut self, seq: u32) {
        self.got += 1;
        self.seen = Some(match self.seen {
            None => (seq, seq.wrapping_sub(1)),
            Some((highest, reported)) if (seq.wrapping_sub(highest) as i32) > 0 => {
                let run = seq.wrapping_sub(highest) - 1;
                if run <= MAX_RUN {
                    self.longest_run = self.longest_run.max(run);
                }
                (seq, reported)
            }
            Some(seen) => seen,
        });
    }

    fn group_at(&mut self, start: u32) -> &mut Group {
        let at = match self.groups.iter().rposition(|g| g.start == start) {
            Some(at) => at,
            None => {
                if self.groups.len() == KEPT_GROUPS {
                    self.groups.pop_front();
                }
                self.groups.push_back(Group {
                    start,
                    data: vec![None; MAX_DATA],
                    parity: Vec::new(),
                    k: 0,
                    done: false,
                });
                self.groups.len() - 1
            }
        };
        &mut self.groups[at]
    }
}

fn hello(seen: bool) -> Vec<u8> {
    let mut datagram = MAGIC.to_vec();
    datagram.extend_from_slice(&[HELLO, seen as u8]);
    datagram
}

fn shard(packet: &[u8]) -> Vec<u8> {
    let mut shard = Vec::with_capacity(SHARD_HEADER + packet.len());
    shard.extend_from_slice(&(packet.len() as u16).to_le_bytes());
    shard.extend_from_slice(&checksum(packet).to_le_bytes());
    shard.extend_from_slice(packet);
    shard
}

// A packet that the parity rebuilt wrongly must not reach KCP, which would take it as it is.
fn checksum(packet: &[u8]) -> u32 {
    packet.iter().fold(0x811c_9dc5, |sum: u32, byte| {
        (sum ^ *byte as u32).wrapping_mul(0x0100_0193)
    })
}

fn packet_of(shard: &[u8]) -> Option<&[u8]> {
    let len = u16::from_le_bytes([*shard.first()?, *shard.get(1)?]) as usize;
    let sum = u32::from_le_bytes(shard.get(2..SHARD_HEADER)?.try_into().ok()?);
    let packet = shard.get(SHARD_HEADER..SHARD_HEADER + len)?;
    (checksum(packet) == sum).then_some(packet)
}

/// Rebuilds the packets a group still lacks, once its parity can make up for them.
fn recover(group: &mut Group, packets: &mut Vec<Vec<u8>>) {
    let k = group.k;
    let missing: Vec<usize> = (0..k).filter(|j| group.data[*j].is_none()).collect();
    if k == 0 || missing.len() > group.parity.len() {
        return;
    }
    // One equation per missing packet: what a parity packet is, less what the packets that
    // arrived put into it, is the missing ones times their coefficients.
    let mut rows: Vec<(Vec<u8>, Vec<u8>)> = group.parity[..missing.len()]
        .iter()
        .map(|(i, parity)| {
            let mut rest = parity.clone();
            for (j, shard) in group.data[..k].iter().enumerate() {
                if let Some(shard) = shard {
                    mul_add(&mut rest, shard, coefficient(k, *i as usize, j));
                }
            }
            let factors = missing
                .iter()
                .map(|j| coefficient(k, *i as usize, *j))
                .collect();
            (factors, rest)
        })
        .collect();
    let solved = solve(&mut rows);
    group.done = true;
    group.data = Vec::new();
    group.parity = Vec::new();
    if solved {
        packets.extend(rows.iter().filter_map(|(_, shard)| Some(packet_of(shard)?.to_vec())));
    }
}

/// Gauss-Jordan elimination over GF(256): leaves in each row the shard of one missing packet.
fn solve(rows: &mut [(Vec<u8>, Vec<u8>)]) -> bool {
    for c in 0..rows.len() {
        let Some(pivot) = (c..rows.len()).find(|r| rows[*r].0[c] != 0) else {
            return false;
        };
        rows.swap(c, pivot);
        let (factors, shard) = std::mem::take(&mut rows[c]);
        let scale = invert(factors[c]);
        let factors: Vec<u8> = factors.iter().map(|f| mul(*f, scale)).collect();
        let mut scaled = vec![0; shard.len()];
        mul_add(&mut scaled, &shard, scale);
        for (r, row) in rows.iter_mut().enumerate() {
            if r != c && row.0[c] != 0 {
                let f = row.0[c];
                for (x, y) in row.0.iter_mut().zip(&factors) {
                    *x ^= mul(f, *y);
                }
                mul_add(&mut row.1, &scaled, f);
            }
        }
        rows[c] = (factors, scaled);
    }
    true
}

/// The fewest parity packets that leave fewer than one group of `k` in 200 beyond repair, with
/// losses taken as independent of each other, and no fewer than a `run` of losses takes.
fn parity_count(k: usize, loss: f32, run: usize) -> usize {
    if k == 0 {
        return 0;
    }
    let p = (loss as f64).clamp(0.0, 0.5);
    // Loss can also mean that the link is full, and then more parity is more of the cause.
    let most = MAX_PARITY.min(k / 3 + 1);
    for m in 1..most {
        let n = k + m;
        let mut term = (1.0 - p).powi(n as i32);
        let mut repairable = term;
        for lost in 0..m {
            term *= (n - lost) as f64 / (lost + 1) as f64 * p / (1.0 - p);
            repairable += term;
        }
        if 1.0 - repairable < 0.005 {
            return m.max(run).min(most);
        }
    }
    most
}

struct Gf {
    exp: [u8; 510],
    log: [u8; 256],
}

fn gf() -> &'static Gf {
    static GF: OnceLock<Gf> = OnceLock::new();
    GF.get_or_init(|| {
        let mut gf = Gf {
            exp: [0; 510],
            log: [0; 256],
        };
        let mut x = 1u16;
        for i in 0..255 {
            gf.exp[i] = x as u8;
            gf.exp[i + 255] = x as u8;
            gf.log[x as usize] = i as u8;
            x <<= 1;
            if x & 0x100 != 0 {
                x ^= 0x11d;
            }
        }
        gf
    })
}

fn mul(a: u8, b: u8) -> u8 {
    if a == 0 || b == 0 {
        return 0;
    }
    let gf = gf();
    gf.exp[gf.log[a as usize] as usize + gf.log[b as usize] as usize]
}

fn invert(a: u8) -> u8 {
    let gf = gf();
    gf.exp[255 - gf.log[a as usize] as usize]
}

// A Cauchy matrix: every square part of it can be inverted, so any `k` of the data and parity
// packets of a group give the group back.
fn coefficient(k: usize, parity: usize, data: usize) -> u8 {
    invert((k + parity) as u8 ^ data as u8)
}

fn mul_add(to: &mut [u8], from: &[u8], factor: u8) {
    let mut products = [0u8; 256];
    for (x, product) in products.iter_mut().enumerate() {
        *product = mul(x as u8, factor);
    }
    for (to, from) in to.iter_mut().zip(from) {
        *to ^= products[*from as usize];
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Carries what each side has to send to the other, except the datagrams `lose` picks.
    fn exchange(
        from: &mut Vec<Vec<u8>>,
        to: &mut Fec,
        answers: &mut Vec<Vec<u8>>,
        mut lose: impl FnMut(usize) -> bool,
    ) -> Vec<Vec<u8>> {
        let mut packets = Vec::new();
        for (n, datagram) in from.drain(..).enumerate() {
            if !lose(n) {
                to.recv(&datagram, &mut packets, answers);
            }
        }
        packets
    }

    #[test]
    fn a_peer_that_has_not_said_hello_gets_the_kcp_packets_as_they_are() {
        let now = Instant::now();
        let (mut fec, mut out, mut packets) = (Fec::new(now), Vec::new(), Vec::new());
        fec.poll(now, &mut out);
        // What a build without this module does with a hello: `kcp_io` drops what is shorter
        // than the 14 bytes of a KCP packet header.
        assert!(out.iter().all(|hello| hello.len() < 14));
        out.clear();
        let packet = [7u8; 1214];
        fec.send(&[packet], &mut out);
        assert_eq!(out, vec![packet.to_vec()]);
        fec.recv(&packet, &mut packets, &mut out);
        assert_eq!(packets, vec![packet.to_vec()]);
    }

    #[test]
    fn packets_lost_on_the_way_are_rebuilt_from_the_parity() {
        let mut now = Instant::now();
        let (mut a, mut b) = (Fec::new(now), Fec::new(now));
        let (mut a_out, mut b_out) = (Vec::new(), Vec::new());
        a.poll(now, &mut a_out);
        exchange(&mut a_out, &mut b, &mut b_out, |_| false);
        exchange(&mut b_out, &mut a, &mut a_out, |_| false);

        let frame = |n: usize| -> Vec<Vec<u8>> {
            (0..20)
                .map(|i| vec![(n * 31 + i) as u8; 40 + (n * 7 + i * 53) % 1175])
                .collect()
        };
        let mut delivered_late = 0;
        for n in 0..60 {
            let sent = frame(n);
            a.send(&sent, &mut a_out);
            // One datagram in twenty is lost, a different one each time.
            let got = exchange(&mut a_out, &mut b, &mut b_out, |i| i == n % 20);
            now += TICK;
            b.poll(now, &mut b_out);
            exchange(&mut b_out, &mut a, &mut a_out, |_| false);
            a_out.clear();
            if n < 20 {
                // Until the loss has been reported there is no parity.
                continue;
            }
            let mut got = got;
            let mut sent = sent;
            got.sort();
            sent.sort();
            if got != sent {
                delivered_late += 1;
            }
        }
        assert_eq!(delivered_late, 0);
    }

    #[test]
    fn nothing_is_added_to_a_link_that_loses_nothing() {
        let mut now = Instant::now();
        let (mut a, mut b) = (Fec::new(now), Fec::new(now));
        let (mut a_out, mut b_out) = (Vec::new(), Vec::new());
        a.poll(now, &mut a_out);
        exchange(&mut a_out, &mut b, &mut b_out, |_| false);
        exchange(&mut b_out, &mut a, &mut a_out, |_| false);
        for _ in 0..20 {
            a.send(&[[1u8; 1214]; 20], &mut a_out);
            assert_eq!(a_out.len(), 20);
            assert_eq!(exchange(&mut a_out, &mut b, &mut b_out, |_| false).len(), 20);
            now += TICK;
            b.poll(now, &mut b_out);
            exchange(&mut b_out, &mut a, &mut a_out, |_| false);
        }
    }
}
