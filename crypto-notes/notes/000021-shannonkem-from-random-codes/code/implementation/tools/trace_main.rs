//! The program that trace.py instruments: one run of the KEM, with a digest of the trace printed after each step.
//! Arguments: set, back end, key number (plus 100000 times a kind of `trace_rare`), coin number, damage, planted leak, threads.
//! Functions named trace_* are not traced.
#![allow(static_mut_refs)]
use shannonkem::*;

const LOG: usize = 1 << 27;
#[no_mangle] static mut trace_hash: u64 = 0;
#[no_mangle] static mut trace_save: [u64; 2] = [0; 2];
#[no_mangle] static mut trace_vec: [u64; 8] = [0; 8];
#[no_mangle] static mut trace_log: [[u32; 2]; LOG] = [[0; 2]; LOG];
#[no_mangle] static mut trace_at: *mut [u32; 2] = &raw mut trace_log as _;
extern "C" {
    fn memcpy(a: *mut u8, b: *const u8, n: usize) -> *mut u8;
    fn memmove(a: *mut u8, b: *const u8, n: usize) -> *mut u8;
    fn memset(a: *mut u8, b: i32, n: usize) -> *mut u8;
    fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32;
    fn printf(f: *const i8, ...) -> i32;
    fn atoi(s: *const i8) -> i32;
}
#[inline(always)]
unsafe fn mix(x: usize) {
    trace_hash = (trace_hash ^ x as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 24 & 0xffff_ffff;
}
#[no_mangle] unsafe extern "C" fn trace_memcpy(a: *mut u8, b: *const u8, n: usize) -> *mut u8 { mix(a as _); mix(b as _); mix(n); memcpy(a, b, n) }
#[no_mangle] unsafe extern "C" fn trace_memmove(a: *mut u8, b: *const u8, n: usize) -> *mut u8 { mix(a as _); mix(b as _); mix(n); memmove(a, b, n) }
#[no_mangle] unsafe extern "C" fn trace_memset(a: *mut u8, b: i32, n: usize) -> *mut u8 { mix(a as _); mix(n); memset(a, b, n) }
/// No thread starts, so the crate runs every part on the calling thread.
#[no_mangle] extern "C" fn pthread_create() -> i32 { 11 }
#[no_mangle] extern "C" fn sched_getaffinity() -> i32 { -1 }
/// A comparison may stop early, so the bytes compared count as part of the trace.
#[no_mangle] unsafe extern "C" fn trace_memcmp(a: *const u8, b: *const u8, n: usize) -> i32 {
    mix(a as _); mix(b as _);
    for i in 0..n { mix(*a.add(i) as usize * 256 + *b.add(i) as usize) }
    memcmp(a, b, n)
}
/// step, result, digest, calls, then (function, digest at its entry) for some early calls and the last 256
#[no_mangle] #[inline(never)]
unsafe extern "C" fn trace_step(step: i32, result: i32) {
    let n = trace_at.offset_from(trace_log.as_ptr()) as usize;
    printf(c"%d %d %lx %ld".as_ptr(), step, result, trace_hash, n);
    let mut i = 0;
    while i < n {
        printf(c" %ld:%u:%x".as_ptr(), i, trace_log[i][1], trace_log[i][0]);
        i += if i + 256 >= n { 1 } else { (1 + i / 64).min(n - 256 - i) };
    }
    printf(c"\n".as_ptr());
    (trace_hash, trace_at) = (0, trace_log.as_mut_ptr());
}
/// The generator of Knuth's MMIX, mixed by a multiplier of MurmurHash3.
#[inline(always)]
fn next(x: &mut u64) -> u8 {
    *x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    ((*x >> 33 ^ *x).wrapping_mul(0xff51_afd7_ed55_8ccd) >> 56) as u8
}
struct Source(u64);
impl Entropy for Source {
    fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error> {
        out.iter_mut().for_each(|o| *o = next(&mut self.0));
        Ok(())
    }
}
/// 0 none; 1 salt; 2 byte 0 of the tag; 3 one bit of z; 4 last byte; 5 z and cells random; 6 z and cells zero; 7 a relabelled byte of the tag; 8 last bit
#[no_mangle] #[inline(never)]
extern "C" fn trace_damage(m: *mut u8, n: usize, how: i32, mut x: u64) {
    let m = unsafe { core::slice::from_raw_parts_mut(m, n) };
    match how {
        1 => m[0] ^= 1,
        2 => m[32] ^= 1,
        3 => m[n / 2] ^= 4,
        4 => m[n - 1] ^= 1,
        5 => for b in &mut m[400..] { *b = next(&mut x) },
        6 => for b in &mut m[400..] { unsafe { core::ptr::write_volatile(b, 0) } },
        7 => m[200] ^= 1,
        8 => m[n - 1] ^= 128,
        _ => (),
    }
}
#[no_mangle] #[inline(never)]
extern "C" fn trace_same(a: *const u8, b: *const u8, n: usize) -> i32 { let mut d = 0; for i in 0..n { d |= unsafe { a.add(i).read_volatile() ^ b.add(i).read_volatile() } } (d == 0) as i32 }
#[no_mangle] static mut trace_room: [u8; 4096] = [0; 4096];
/// Input for the sender's sampler: bytes of the tag, zeros, ones, or a number just over 2^512 / n, whose first product carries out of the sum in every word.
#[no_mangle] #[inline(never)]
unsafe extern "C" fn trace_edge(ct: *const u8, how: i32, n: u64) {
    let mut rest = 1;
    for i in 0..4096 { (&raw mut trace_room[i]).write_volatile(match how % 4 { 0 => *ct.add(32 + i % 200), 2 => 0, _ => 255 }) }
    if how % 4 == 1 { for i in (1..64).rev() { (&raw mut trace_room[i]).write_volatile((rest * 256 / n) as u8); rest = rest * 256 % n } }
}
#[no_mangle] static mut trace_kind: i32 = 0;
/// At full size. Kind 1: the key uses all of 192 neighbouring columns, which needs the last registers of the grid.
/// Kind 2: words 3 and 5 of the sender have no place and three places from k on, so that their lists are filled up.
/// The rare public events: 3, 4 the key uses all of 14 blocks of 128 columns; 5 three quarters of the sender's places are from k on.
/// Kind 6: words 20, 63 and the last of the key have nine columns close together, and word 7 of the sender has all places from k on.
#[no_mangle] #[inline(never)]
unsafe extern "C" fn trace_rare(x: *mut [u8; 8], n: usize, k: usize, t: usize, who: usize) {
    let set = |word: usize, i: usize, rank: usize| x.add(word * t + i).write_volatile((rank as u64).to_le_bytes());
    if trace_kind == 1 && who == 0 { for i in 0..192 { set(i % 64, 2 - i / 64, k + 1536 + i) } }
    if (trace_kind + 1) / 2 == 2 && who == 0 { for i in 0..128 * 14 { set(i % 64, 27 - i / 64, k + 1536 * trace_kind as usize + i) } }
    if trace_kind == 5 && who == 1 { for i in 0..n / 16 { set(0, 2 * i, k + u64::from_le_bytes(x.add(2 * i).read_volatile()) as usize % (k - t)) } }
    if trace_kind == 6 && who == 0 { for i in 0..9 { set(20, i, k + 2624 - 8 * i); set(63, i, k + 2625 - 8 * i); set(n / 8 / t - 1, i, k + 2627 - 8 * i) } for i in 0..20 { set(30 + i, 0, k + 2562 + 4 * i) } }
    if trace_kind == 6 && who == 1 { for i in 0..t { set(7, i, k + 97 * i) } }
    if trace_kind == 2 && who == 1 { for i in 0..t { set(3, i, 97 * i); set(5, i, if i < 3 { k + 1000 * i } else { 89 * i }) } }
}
unsafe fn kem<R: KemSet>(backend: Backend, mut key: u64, coin: u64, damage: i32, threads: usize) {
    let (o, mut r, mut x) = (Options { memory: Memory::BestEffort, backend, threads }, Source(coin), !coin);
    let hedge = Hedge::new(&mut core::array::from_fn(|_| next(&mut x)), o.memory).unwrap();
    let mut secret: Vec<u8> = (0..R::SECRET_BYTES).map(|_| next(&mut key)).collect();
    trace_step(0, (backend.resolve() == backend) as i32);
    let (sk, pk) = SecretKey::<R>::untried(&mut secret, o).unwrap();
    trace_step(1, sk.tries() as i32);
    let (mut ct, k) = pk.encapsulate(&hedge, &mut r, o).unwrap();
    trace_step(2, 0);
    trace_damage(ct.as_mut_ptr(), ct.len(), damage, coin);
    let k2 = sk.decapsulate(&ct, o).unwrap();
    trace_step(3, trace_same(k.expose().as_ptr(), k2.expose().as_ptr(), R::KEY_BYTES));
    trace_edge(ct.as_mut_ptr(), damage, SecretKey::<R>::TWICE_K);
    SecretKey::<R>::ranks_only(unsafe { &mut trace_room });
    trace_step(4, 0);
    // on toys only, to save time
    if ct.len() < 1 << 16 {
        let shown = sk.decapsulate_or_refuse(&ct, o).unwrap().is_some();
        trace_step(5, shown as i32);
    }
}
#[no_mangle]
unsafe extern "C" fn main(n: i32, v: *const *const i8) -> i32 {
    if n != 8 { return 2 }
    let a: [i32; 7] = core::array::from_fn(|i| atoi(*v.add(i + 1)));
    trace_kind = a[2] / 100000;
    #[cfg(planted)]
    PLANTED.store(a[5] as u16, core::sync::atomic::Ordering::Relaxed);
    let f = [kem::<ShannonKem1>, kem::<ShannonKem3>, kem::<ShannonKem5>, kem::<Tk>, kem::<Tl>, kem::<Tm>, kem::<Tn>, kem::<To>, kem::<Tg>, kem::<Th>][a[0] as usize];
    f([Backend::Avx512, Backend::Avx2, Backend::Portable][a[1] as usize], a[2] as u64 % 100000, a[3] as u64, a[4], a[6] as usize);
    0
}
