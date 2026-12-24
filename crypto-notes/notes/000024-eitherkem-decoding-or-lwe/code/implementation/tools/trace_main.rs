//! The program that trace.py instruments: every call that handles a secret, with a digest of the trace printed after each.
//! Arguments: set, back end, number of the secrets, change, planted leak. Functions named trace_* are not traced.
#![allow(static_mut_refs)]
use eitherkem::*;

// The digest, `trace_step` and `next`, cut from ShannonKEM's trace_main.rs.
include!(env!("SUPPORT"));

struct Source(u64);
impl Entropy for Source {
    fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error> {
        Ok(out.iter_mut().for_each(|o| *o = next(&mut self.0)))
    }
}
/// What becomes of the ciphertext a = a1 | a2, given another one, b, for the same key; a2 has `len2` bytes.
/// 0 nothing; 1 the last byte of a2; 2 the last byte of a1; in a2: 3 the tag, 4 the salt, 5 z_0, 6 zeros, 7 a body of ones;
/// in a1: 8 the salt, 9 the tag; 10 a1 | b2; 11 b1 | a2; 12 the last bytes of both parts
#[no_mangle]
#[inline(never)]
extern "C" fn trace_change(a: *mut u8, b: *const u8, len: usize, len2: usize, how: i32) {
    let (a, b, at) = unsafe { (core::slice::from_raw_parts_mut(a, len), core::slice::from_raw_parts(b, len), len - len2) };
    let copy = |a: &mut [u8], from: usize, to: usize, f: &dyn Fn(usize) -> u8| (from..to).for_each(|i| unsafe { (&raw mut a[i]).write_volatile(f(i)) });
    match how {
        0 => (),
        6 => copy(a, at, len, &|_| 0),
        7 => copy(a, at + 272, len, &|_| 0xff),
        10 => copy(a, at, len, &|i| b[i]),
        11 => copy(a, 0, at, &|i| b[i]),
        12 => (a[at - 1], a[len - 1]) = (a[at - 1] ^ 1, a[len - 1] ^ 1),
        _ => a[[0, len - 1, at - 1, at + 40, at, at + 272, 0, 0, 0, 40][how as usize]] ^= 1,
    }
}
#[inline(never)]
unsafe fn calls<R: KemSet>(len2: usize, backend: Backend, secret: u64, change: i32) {
    let (o, rng) = (Options { memory: Memory::BestEffort, backend, threads: 1 }, &mut Source(secret));
    trace_step(0, (backend.resolve() == backend) as i32);
    let hedge = Hedge::<R>::new(&mut core::array::from_fn(|_| next(&mut rng.0)), o.memory).unwrap();
    trace_step(1, 0);
    let (sk, pk) = SecretKey::<R>::generate(&hedge, rng, o).unwrap();
    trace_step(2, 0);
    let (sk, _) = SecretKey::<R>::restore(R::IDS, &mut sk.expose().to_vec(), o).unwrap();
    trace_step(3, 0);
    let (mut a, key) = pk.encapsulate(&hedge, rng, o).unwrap();
    trace_step(4, 0);
    let (b, _) = pk.encapsulate(&hedge, rng, o).unwrap();
    trace_step(5, 0);
    trace_change(a.as_mut_ptr(), b.as_ptr(), a.len(), len2, change);
    let back = sk.decapsulate(&a, o).unwrap();
    trace_step(6, 0);
    let same = key == back;
    trace_step(7, same as i32);
    let same = key.equals(back.expose());
    trace_step(8, same as i32);
    drop((sk, pk, hedge, key, back));
    trace_step(9, 0);
}
#[no_mangle]
unsafe extern "C" fn main(n: i32, v: *const *const i8) -> i32 {
    if n != 6 { return 2 }
    let [set, backend, secret, change, _leak] = core::array::from_fn(|i| atoi(*v.add(i + 1)) as usize);
    #[cfg(planted)]
    PLANTED.store(_leak as u16, core::sync::atomic::Ordering::Relaxed);
    let backend = [Backend::Avx512, Backend::Avx2, Backend::Portable][backend];
    [calls::<EitherKem1>, calls::<EitherKem3>, calls::<EitherKem5>][set]([80560, 107288, 134042][set], backend, secret as u64, change as i32);
    0
}
