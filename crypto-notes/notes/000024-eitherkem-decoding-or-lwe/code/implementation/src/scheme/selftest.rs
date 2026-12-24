//! The self-test: the LWE component and the combination on two toy sets, against a known answer (the line "self" of vectors/parts.txt).
//! It catches faults that a round trip does not, such as missing noise or a key left out of the final hash. Nothing here is secret.
use super::combination::{check, combine, fresh, seed, split, SEED2, WORK};
use super::keccak::{x, Stream};
use super::lwe::Secret;
use super::{How, Plan, MESSAGE, SALT};
use crate::sys::Cpu;
use crate::{Entropy, Error, Memory, Options, DRAW_BYTES};
use core::sync::atomic::{AtomicBool, AtomicU8, Ordering::Relaxed};

const SMALL: Plan = Plan { id: 0xb7, pid: 0xc8, kb: 32, n: 128, la: 16, blocks: 2, counts: [80, 119, 48, 9] }.checked();
const WIDER: Plan = Plan { id: 0xb6, pid: 0xc9, kb: 48, la: 25, ..SMALL }.checked();
/// From the second implementation.
pub(crate) const ANSWER: u128 = 0xc7292e0e3ff2e32703bd860b64124cb9;

struct Inputs(Stream);
impl Entropy for Inputs {
    fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error> {
        self.0.read(out);
        Ok(())
    }
}
#[inline(never)]
fn answer(cpu: Cpu) -> Result<u128, Error> {
    let (hedge, mut all): ([u8; 48], Vec<u8>) = (core::array::from_fn(|i| i as u8), vec![]);
    for h in [&SMALL, &WIDER].map(|p| How { p, cpu, memory: Memory::BestEffort }) {
        let rng = &mut Inputs(x(h.cpu, 0, &[b"self", &[h.p.pid]]));
        let (mut h1, mut h2, mut work, mut sigma2, mut coins) = ([0; 48], [0; 48], [0; WORK], [0; SEED2], [0; SALT + MESSAGE]);
        split(h, &hedge, &mut h1, &mut h2);
        seed(h, &h2, rng, &mut work, &mut sigma2)?;
        // h1 stands for ct1, the hedge for K1, and pkh2 for pkh1.
        let ((sk, pk), k1, mut ct) = (Secret::new(h, &sigma2)?, &hedge[..h.p.kb], [&h1[..], &vec![0; h.p.ct()]].concat());
        fresh(h, &pk.hash, &h2, rng, &mut work, &mut coins)?;
        let k2 = pk.seal(h, &coins, &mut ct[48..])?;
        all.extend(check(h, &pk.hash, &pk.name));
        all.extend(&*combine(h, &pk.name, k1, &k2, &ct)?);
        for flip in [0, 1] {
            *ct.last_mut().unwrap() ^= flip;
            let (k2, rejected) = sk.open(h, &ct[48..])?;
            all.extend(combine(h, sk.name(), k1, &k2, &ct)?.iter().chain([&rejected]));
        }
    }
    Ok(u128::from_be_bytes(x(cpu, 13, &[&all]).take()))
}
impl How {
    /// The choices of a call, once their back end has passed the self-test in this process. After one wrong answer every call fails.
    #[inline(never)]
    pub(crate) fn new(p: &'static Plan, o: Options) -> Result<How, Error> {
        static PASSED: AtomicU8 = AtomicU8::new(0);
        static FAILED: AtomicBool = AtomicBool::new(false);
        let (cpu, bit) = (Cpu::new(o.backend), 1 << o.backend as u8);
        if PASSED.load(Relaxed) & bit == 0 {
            match answer(cpu) {
                Ok(ANSWER) => _ = PASSED.fetch_or(bit, Relaxed),
                Err(Error::Memory) => return Err(Error::Memory),
                _ => FAILED.store(true, Relaxed),
            }
        }
        if FAILED.load(Relaxed) {
            return Err(Error::SelfTest);
        }
        Ok(How { p, cpu, memory: o.memory })
    }
}
