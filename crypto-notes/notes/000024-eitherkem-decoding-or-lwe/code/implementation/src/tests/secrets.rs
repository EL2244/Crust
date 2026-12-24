//! That secrets are protected while in use, and gone afterwards.
use super::*;

/// Copies the stack below this frame, which calls that have returned have left behind.
#[allow(unsafe_code)]
#[inline(never)]
fn dead_stack(out: &mut [u8]) {
    let here = core::hint::black_box(out.as_ptr() as usize ^ out.as_ptr() as usize) + (&raw const out) as usize;
    for (i, byte) in out.iter_mut().enumerate() {
        // SAFETY: not sound by the rules of the language; a test thread has 2 MB of mapped stack, and the bytes are only compared.
        *byte = unsafe { core::ptr::read_volatile(((here & !7) - 128 - (192 << 10) + i) as *const u8) };
    }
}
/// Clears what the test itself has left there, so that whatever is found comes from the call under test.
#[inline(never)]
fn clear_stack() {
    crate::sys::wipe(&mut [0u64; (192 << 10) / 8 + 64]);
}
/// After each call, while the keys are still in use, no eight bytes in a row of a secret of this crate lie on the dead stack.
#[test]
fn nothing_left_on_the_stack() {
    type R = L1;
    let (o, h, ids, mut stack) = (O, How::untested(R::PLAN, O), R::IDS, vec![0; 192 << 10]);
    // The secrets, computed ahead by the formulas of the specification.
    let whole: [u8; 48] = from_fn(|i| i as u8);
    let (h1_h2, mut rng) = (read(&mut stream(33, &[&ids, &whole]), 96), Listed::vector(ids, 3));
    let coin = |d: u8, info: &[u8], input: &[u8; DRAW_BYTES]| {
        let mut coin = *input;
        stream(55, &[&ids, &[d], info, &h1_h2[48..], &input[40..]]).read(&mut coin[40..]);
        coin
    };
    let sigma2 = read(&mut stream(57, &[&ids, &coin(57, &ids, &rng.inputs[2]), &coin(57, &ids, &rng.inputs[3])]), 48);
    let mut secrets: Vec<(&str, Vec<u8>)> = vec![("H", whole.to_vec()), ("h1, h2", h1_h2.clone()), ("sigma2", sigma2.clone())];
    secrets.extend(rng.inputs[..8].iter().map(|input| ("entropy input", input.to_vec())));
    secrets.extend([2, 3].map(|j| ("coin", coin(57, &ids, &rng.inputs[j])[40..].to_vec())));
    let check = |step: &str, secrets: &[(&str, Vec<u8>)], stack: &mut [u8]| {
        dead_stack(stack);
        for (name, secret) in secrets {
            for piece in secret.chunks_exact(8) {
                assert!(!stack.windows(8).any(|w| w == piece), "{name} on the stack after {step}");
            }
        }
    };
    clear_stack();
    let hedge = Hedge::<R>::new(&mut whole.clone(), o.memory).unwrap();
    check("Hedge::new", &secrets, &mut stack);
    clear_stack();
    let (sk, pk) = SecretKey::<R>::generate(&hedge, &mut rng, o).unwrap();
    dead_stack(&mut stack);
    for piece in sk.expose()[..48].chunks_exact(8) {
        assert!(!stack.windows(8).any(|w| w == piece), "ShannonKEM's master seed on the stack after generate");
    }
    check("generate", &secrets, &mut stack);
    assert_eq!(sk.expose()[SK1..TAIL], sigma2[..]);
    secrets.push(("ShannonKEM's master seed", sk.expose()[..48].to_vec()));
    secrets.push(("a, zeta", read(&mut stream(53, &[&ids[1..], &sigma2]), 120)));
    let pkh2 = pk.second.hash;
    let fresh = read(&mut stream(54, &[&ids[1..], &pkh2, &coin(54, &pkh2, &rng.inputs[6]), &coin(54, &pkh2, &rng.inputs[7])]), SALT + 32);
    secrets.push(("the message of the LWE component", fresh[SALT..].to_vec()));
    secrets.push(("the pre-key", read(&mut stream(49, &[&ids[1..], &pk.second.bytes[..SEED], &fresh]), 40)));
    secrets.extend([6, 7].map(|j| ("coin", coin(54, &pkh2, &rng.inputs[j])[40..].to_vec())));
    let mut copy = sk.expose().to_vec();
    clear_stack();
    let loaded = load::<R>(ids, &mut copy, o).unwrap().0;
    check("restore", &secrets, &mut stack);
    clear_stack();
    let (ct, key) = pk.encapsulate(&hedge, &mut rng, o).unwrap();
    check("encapsulate", &secrets, &mut stack);
    let (c1, c2) = split::<R>(&ct);
    assert_eq!(c2[..SALT], fresh[..SALT]);
    secrets.push(("k1", sk.first.decapsulate(c1, o).unwrap().expose().to_vec()));
    secrets.push(("k2", sk.second.open(h, c2).unwrap().0[..32].to_vec()));
    secrets.push(("k2 of a rejected ciphertext", sk.second.open(h, &flipped(c2, HEAD)).unwrap().0[..32].to_vec()));
    secrets.push(("the shared key", key.expose().to_vec()));
    rng.next = 4;
    clear_stack();
    let again = pk.encapsulate(&hedge, &mut rng, o).unwrap();
    check("encapsulate", &secrets, &mut stack);
    clear_stack();
    let back = loaded.decapsulate(&ct, o).unwrap();
    check("decapsulate", &secrets, &mut stack);
    let changed = flipped(&ct, C2 + HEAD);
    clear_stack();
    let other = loaded.decapsulate(&changed, o).unwrap();
    check("decapsulate, rejected", &secrets, &mut stack);
    clear_stack();
    let same = back == key && again.1 == key && other != key;
    check("the comparison", &secrets, &mut stack);
    assert!(same);
}

/// None of the short secrets lies in a register or on the stack while the caller's source runs, or after a call. The secrets are computed last.
#[test]
#[cfg(target_arch = "x86_64")]
#[allow(unsafe_code)]
fn nothing_in_registers() {
    #[repr(align(64))]
    struct Shot([u8; 204 << 10]);
    static mut SHOT: Shot = Shot([0; 204 << 10]);
    /// The vector registers, the general ones, and the stack from 192 kB below to 8 kB above its top.
    #[inline(always)]
    fn shot() -> Vec<u8> {
        // SAFETY: one thread uses SHOT, and its stack is mapped on both sides.
        unsafe {
            core::arch::asm!(".set at, 3072", r".irp r,rax,rbx,rcx,rdx,rsi,rdi,rbp,r8,r9,r10,r11,r12,r13,r14,r15; movq %\r, {s}+at(%rip); .set at, at+8; .endr",
                "movl $0xe6, %eax", "xorl %edx, %edx", "xsave {s}(%rip)", "leaq -196608(%rsp), %rsi", "leaq {s}+4096(%rip), %rdi", "movl $204800, %ecx", "rep movsb",
                s = sym SHOT, out("rax") _, out("rdx") _, out("rsi") _, out("rdi") _, out("rcx") _, options(att_syntax));
            (*(&raw const SHOT)).0.to_vec()
        }
    }
    struct Spy(Listed, Vec<Vec<u8>>);
    impl Entropy for Spy {
        fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error> {
            let seen = shot();
            self.1.push(seen);
            self.0.draw(out)
        }
    }
    macro_rules! seen {
        ($spy:ident, $call:expr) => {{
            let (result, seen) = ($call, shot());
            $spy.1.push(seen);
            result
        }};
    }
    #[inline(never)]
    fn run(o: Options) {
        let bytewise = |len: usize, f: &dyn Fn(usize) -> u8| Vec::from_iter((0..len).map(|i| core::hint::black_box(f(i))));
        let (whole, h, mut spy) =
            (|| bytewise(48, &|i| (7 * i * i % 251) as u8), How::untested(L1::PLAN, o), Spy(Listed::vector(L1::IDS, 4), vec![]));
        let hedge = seen!(spy, Hedge::<L1>::new(whole().as_mut_slice().try_into().unwrap(), o.memory)).unwrap();
        let (sk, pk) = seen!(spy, SecretKey::generate(&hedge, &mut spy, o)).unwrap();
        let (ct, key) = seen!(spy, pk.encapsulate(&hedge, &mut spy, o)).unwrap();
        let back = seen!(spy, sk.decapsulate(&ct, o)).unwrap();
        let (bad1, bad2) = (flipped(&ct, 300), flipped(&ct, C2 + 300));
        let others = [seen!(spy, sk.decapsulate(&bad1, o)).unwrap(), seen!(spy, sk.decapsulate(&bad2, o)).unwrap()];
        assert!(seen!(spy, back == key));
        let mut stored = bytewise(160, &|i| sk.expose()[i]);
        seen!(spy, load::<L1>(L1::IDS, &mut stored, o)).unwrap();
        seen!(spy, core::hint::black_box(&<[u8; 32]>::try_from(key.expose()).unwrap()).len());

        let (mut h1, mut h2, mut work, mut fresh) = ([0; 48], [0; 48], [0; combination::WORK], [0; SALT + MESSAGE]);
        combination::split(h, &whole(), &mut h1, &mut h2);
        spy.0.next = 6;
        combination::fresh(h, &pk.second.hash, &h2, &mut spy.0, &mut work, &mut fresh).unwrap();
        let (k1, k2) = (sk.first.decapsulate(&ct[..C2], o).unwrap(), sk.second.open(h, &ct[C2..]).unwrap().0);
        let a_zeta = read(&mut stream(53, &[&[h.p.pid], &sk.expose()[SK1..TAIL]]), 120);
        let secrets =
            [&whole()[..], &h1, &h2, &sk.expose()[..48], &sk.expose()[SK1..TAIL], &a_zeta, &fresh[SALT..], k1.expose(), &k2, key.expose()]
                .map(<[u8]>::to_vec);
        assert!(fresh[..SALT] == ct[C2..][..SALT]);
        let field = |d: u8, info: &[u8], j: usize| read(&mut stream(55, &[&L1::IDS, &[d], info, &h2, &spy.0.inputs[j][40..]]), 48);
        let key_coins = read(&mut stream(48, &[&[h.p.pid], &a_zeta[..80]]), 136 + 8 * h.p.n * h.p.la);
        let coins = read(&mut stream(49, &[&[h.p.pid], &key_coins[..SEED], &fresh[..SALT + 32]]), HEAD + 8 * h.p.n * LB);
        let more = [
            &field(57, &L1::IDS, 2)[..],
            &field(57, &L1::IDS, 3),
            &field(54, &pk.second.hash, 6),
            &field(54, &pk.second.hash, 7),
            &key_coins[SEED..],
            &coins[..40],
            &coins[HEAD..],
            &sk.second.open(h, &bad2[C2..]).unwrap().0,
            sk.first.decapsulate(&bad1[..C2], o).unwrap().expose(),
            others[0].expose(),
            others[1].expose(),
        ]
        .map(<[u8]>::to_vec);
        let pieces: std::collections::HashSet<&[u8]> = secrets.iter().chain(&more).flat_map(|s| s.windows(8)).collect();
        // Eight draws and eight calls; the last shot is the control, with the key copied to the stack.
        let found = Vec::from_iter(spy.1.iter().map(|seen| seen.windows(8).any(|w| pieces.contains(w))));
        assert_eq!(found, Vec::from_iter((0..17).map(|i| i == 16)));
    }
    for o in [O, Options { backend: Backend::Avx2, threads: 2, ..O }] {
        let deep = move || (core::hint::black_box(&mut [0u8; 16 << 10]), crate::sys::scrubbed(|| ()), run(o)).2;
        std::thread::Builder::new().stack_size(8 << 20).spawn(deep).unwrap().join().unwrap()
    }
}

#[cfg(target_os = "linux")]
mod memory {
    use super::*;
    use std::{fs, hint::black_box, os::unix::fs::FileExt};

    /// A mark for 64 bytes. Vectors of small numbers are told apart only by so many.
    fn mark(run: &[u64]) -> u64 {
        run.iter().fold(1, |sum: u64, x| (sum ^ x).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29))
    }
    /// The aligned groups of 8 bytes, and the marks of those of 64, in the writable memory of this process, sorted.
    fn snapshot() -> Vec<u64> {
        let (file, mut all, mut page) = (fs::File::open("/proc/self/mem").unwrap(), vec![], vec![0u64; 512]);
        for line in fs::read_to_string("/proc/self/maps").unwrap().lines().filter(|line| line.contains(" rw")) {
            let [from, to] = [0, 1].map(|i| u64::from_str_radix(line.split(['-', ' ']).nth(i).unwrap(), 16).unwrap());
            for at in (from..to).step_by(4096) {
                if file.read_exact_at(narrow_mut(&mut page), at).is_ok() && page.iter().any(|&x| x != 0) {
                    all.extend(page.iter().copied().filter(|&x| x != 0).chain(page.chunks(8).map(mark)))
                }
            }
        }
        all.sort_unstable();
        all.dedup();
        all.shrink_to_fit();
        all
    }
    /// Leaves room on the stack, so that the snapshot does not overwrite what `f` left behind.
    #[inline(never)]
    fn deep(f: &dyn Fn()) {
        let room = [0u8; 32 << 10];
        black_box(&room);
        black_box(f)();
        black_box(&room);
    }
    /// The inputs of a vector, from a sponge on the stack. `Listed` would leave its own copy of them on the heap.
    struct Flowing(Stream);
    impl Entropy for Flowing {
        fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error> {
            self.0.read(out);
            Ok(())
        }
    }
    /// After each kind of call, with all values dropped, no secret is left. The test computes the secrets only after the snapshot.
    #[test]
    fn residue() {
        for last in 0..7u32 {
            let (i, h, o) = (black_box(100 + last), How::untested(L1::PLAN, O), Options { threads: 2, ..O });
            let fill = |bytes: &mut [u8]| bytes.iter_mut().zip(1..).for_each(|(b, n)| *b = black_box(n * n * i % 251) as u8);
            let calls = |last| {
                let (bytes, rng) = (&mut [0; 48], &mut Flowing(stream(0, &[&L1::IDS, b"pair", &i.to_le_bytes()])));
                fill(bytes);
                let hedge = Hedge::<L1>::new(bytes, o.memory).unwrap();
                let (sk, pk) = (last > 0).then(|| SecretKey::<L1>::generate(&hedge, rng, o).unwrap())?;
                if last == 2 {
                    drop(load::<L1>(L1::IDS, &mut sk.expose().to_vec(), o).unwrap())
                }
                let (ct, key) = (last > 2).then(|| pk.encapsulate(&hedge, rng, o).unwrap())?;
                match last {
                    4 => drop(sk.decapsulate(&ct, o).unwrap()),
                    5 => drop(sk.decapsulate(&flipped(&ct, C2 + HEAD), o).unwrap()),
                    6 => drop(sk.decapsulate(&flipped(&ct, 0), o).unwrap() == key),
                    _ => (),
                }
                Some((sk, ct, key))
            };
            deep(&|| drop(calls(last)));
            let left = snapshot();

            let ((sk, ct, key), mut hedge, rng) = (calls(3).unwrap(), [0; 48], &mut Listed::vector(L1::IDS, i));
            fill(&mut hedge);
            let (mut h1, mut h2, mut work, mut fresh) = ([0; 48], [0; 48], [0; combination::WORK], [0; SALT + MESSAGE]);
            combination::split(h, &hedge, &mut h1, &mut h2);
            rng.next = 6;
            combination::fresh(h, sk.second.short[SEED..][..64].try_into().unwrap(), &h2, rng, &mut work, &mut fresh).unwrap();
            assert!(fresh[..SALT] == ct[C2..][..SALT]);
            let a_zeta = read(&mut stream(53, &[&[h.p.pid], &sk.expose()[SK1..TAIL]]), 120);
            let key_coins = read(&mut stream(48, &[&[h.p.pid], &a_zeta[..80]]), 136 + 8 * h.p.n * h.p.la);
            let coins = read(&mut stream(49, &[&[h.p.pid], &key_coins[..SEED], &fresh[..SALT + 32]]), 272 + 8 * h.p.n * LB);
            let (k1, k2) = (sk.first.decapsulate(&ct[..C2], O).unwrap(), sk.second.open(h, &ct[C2..]).unwrap().0);
            let ends = [&key_coins[136..], &coins[272..]].map(|x| [&x[..200], &x[x.len() - 200..]].concat()).concat();
            let keys = [k1.expose(), &k2, key.expose(), &sk.second.open(h, &flipped(&ct[C2..], HEAD)).unwrap().0].concat();
            let strings =
                [&hedge[..], &h1, &h2, &sk.expose()[..48], &sk.expose()[SK1..TAIL], &a_zeta, &fresh[SALT..], &coins[..40], &ends, &keys];
            let mut rest = &coins[272..];
            let sent = sample(h, LB, &mut |out| std::io::Read::read_exact(&mut rest, out).unwrap()).unwrap();
            let found = |all: &[u64]| {
                let group = |bytes: &[u8], i: usize| u64::from_le_bytes(bytes.as_chunks().0[i]);
                let string = |s: &[u8]| s.windows(8).any(|w| all.binary_search(&group(w, 0)).is_ok());
                let vector =
                    |v: &[i16]| v.windows(32).any(|w| all.binary_search(&mark(&from_fn::<_, 8, _>(|i| group(narrow(w), i)))).is_ok());
                (strings.map(string), [vector(&sk.second.vectors), vector(&sent)])
            };
            assert_eq!(found(&left), ([false; 10], [false; 2]), "left after call {last}");
            // The search does find secrets that are there.
            assert!(last > 0 || found(&snapshot()) == ([true; 10], [true; 2]));
        }
    }
    /// By the flags of their pages, secret buffers are locked and left out of core dumps, and working memory is wiped in a forked child.
    #[test]
    fn protection() {
        let flags = |bytes: &[u8]| {
            let (maps, at) = (fs::read_to_string("/proc/self/smaps").unwrap(), bytes.as_ptr() as u64);
            let ends_later =
                |line: &str| line.split(['-', ' ']).nth(1).is_some_and(|end| u64::from_str_radix(end, 16).is_ok_and(|end| end > at));
            let line = maps.lines().skip_while(|line| !ends_later(line)).find(|line| line.starts_with("VmFlags")).unwrap();
            [" lo", " dd", " wf"].map(|flag| line.contains(flag))
        };
        let o = Options { memory: Memory::Locked, ..O };
        let all = || -> Result<(), Error> {
            let (hedge, rng) = (Hedge::<L1>::new(&mut from_fn(|i| i as u8), o.memory)?, &mut Listed::vector(L1::IDS, 0));
            let (sk, pk) = SecretKey::<L1>::generate(&hedge, rng, o)?;
            let (key, loaded) =
                (sk.decapsulate(&pk.encapsulate(&hedge, rng, o)?.0, o)?, load::<L1>(L1::IDS, &mut sk.expose().to_vec(), o)?.0);
            assert_eq!(
                [sk.expose(), loaded.expose(), &sk.second.short, narrow(&sk.second.vectors), key.expose(), &hedge.second].map(flags),
                [[true, true, false]; 6]
            );
            assert_eq!(flags(&How::new(L1::PLAN, o)?.scratch(1)?), [true; 3]);
            Ok(())
        };
        match all() {
            Err(Error::Memory) if std::env::var_os("LOW_MEMLOCK").is_some() => {
                println!("not tested: the limit on locked memory is too low")
            }
            result => result.unwrap(),
        }
    }
    /// Whether `f` gives true in a forked child.
    #[allow(unsafe_code)]
    fn in_child(f: impl FnOnce() -> bool) -> bool {
        extern "C" {
            fn fork() -> i32;
            fn waitpid(pid: i32, status: &mut i32, options: i32) -> i32;
            fn alarm(seconds: u32) -> u32;
            fn _exit(code: i32) -> !;
        }
        // SAFETY: the child runs on this thread's data, starts no thread and leaves by _exit.
        unsafe {
            let (pid, mut status) = (fork(), -1);
            if pid == 0 {
                alarm(900);
                _exit(!std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_or(false) as i32)
            }
            pid > 0 && waitpid(pid, &mut status, 0) == pid && status == 0
        }
    }
    /// A forked child and several threads get from the hedge and the keys what one thread gets.
    #[test]
    fn fork_and_threads() {
        let (hedge, (sk, pk, ct, key, mut rng)) = (hedge::<L1>(), vector::<L1>(0, O));
        let stored = sk.expose().to_vec();
        rng.next = 4;
        assert!(in_child(|| {
            let again = pk.encapsulate(&hedge, &mut rng, O).unwrap();
            again.0 == ct && again.1 == key && sk.decapsulate(&ct, O).unwrap() == key && sk.expose() == stored
        }));
        assert!(!in_child(|| false));
        std::thread::scope(|s| {
            (0..3).for_each(|_| drop(s.spawn(|| (0..3).for_each(|_| assert!(sk.decapsulate(&ct, O).unwrap() == key)))));
            (0..100).for_each(|_| (release_memory(), std::thread::sleep(std::time::Duration::from_millis(3))).0);
        });
    }
    /// Under a limit on locked memory Decaps gives the right key or `Error::Memory`, from the same limit on for accepted and rejected
    /// ciphertexts, and after the error nothing stays locked. The other calls meet the limit 0 only.
    #[test]
    #[allow(unsafe_code)]
    fn low_limit() {
        extern "C" {
            fn getrlimit(what: i32, limits: &mut [u64; 2]) -> i32;
            fn setrlimit(what: i32, limits: &[u64; 2]) -> i32;
            fn setuid(user: u32) -> i32;
        }
        let (hedge, (sk, pk, ct, _, mut rng), o) = (hedge::<L1>(), vector::<L1>(0, O), Options { memory: Memory::Locked, ..O });
        let texts = [ct.clone(), flipped(&ct, 300), flipped(&ct, C2 + 300)];
        let keys = texts.each_ref().map(|ct| sk.decapsulate(ct, O).unwrap());
        let free =
            || fs::read_to_string("/proc/self/status").unwrap().lines().any(|line| line.split_whitespace().eq(["VmLck:", "0", "kB"]));
        assert!(in_child(|| {
            let mut limits = [0; 2];
            // SAFETY, here and below: calls on this process alone; 8 names locked memory. The limit does not bind root, so the child steps down.
            unsafe { (setuid(65534), assert!(getrlimit(8, &mut limits) == 0)) };
            let works = |i: usize, pages: u64| {
                assert!(unsafe { setrlimit(8, &[pages << 12, limits[1]]) } == 0);
                match (release_memory(), sk.decapsulate(&texts[i], o)).1 {
                    Ok(key) => (assert!(key == keys[i]), true).1,
                    Err(error) => (assert!(error == Error::Memory && free()), false).1,
                }
            };
            let (top, skip) = (limits[1].min(8 << 20) >> 12, std::env::var_os("LOW_MEMLOCK").is_some());
            let least = from_fn::<_, 3, _>(|i| Vec::from_iter(0..=top).partition_point(|&pages| !works(i, pages)) as u64);
            assert!(
                least == [least[0]; 3] && (least[0] <= top || skip) && (0..least[0]).step_by(64).chain([0]).all(|pages| !works(0, pages))
            );
            let (mut bytes, mut stored) = (from_fn(|i| i as u8), sk.expose().to_vec());
            let errors = [
                Hedge::<L1>::new(&mut bytes, o.memory).err(),
                load::<L1>(L1::IDS, &mut stored, o).err(),
                pk.encapsulate(&hedge, &mut rng, o).err(),
                SecretKey::generate(&hedge, &mut rng, o).err(),
            ];
            errors == [Some(Error::Memory); 4] && bytes == [0; 48] && stored == [0; 160] && sk.decapsulate(&ct, O).unwrap() == keys[0]
        }));
    }
    /// The LWE component and the combination use less than a quarter of the stack that is scrubbed.
    #[test]
    fn stack() {
        const SIZE: usize = 2 * crate::sys::SCRUB;
        #[inline(never)]
        fn paint() -> u64 {
            black_box(&mut [0xa5u8; SIZE]).as_ptr() as u64
        }
        for o in backends() {
            let (h, file, mut stack) = (How::untested(L1::PLAN, o), fs::File::open("/proc/self/mem").unwrap(), vec![0; SIZE]);
            let (rng, mut work, mut sigma2, mut fresh, mut h1) =
                (&mut Listed::vector(L1::IDS, 0), [0; combination::WORK], [0; 48], [0; SALT + MESSAGE], [0; 48]);
            let bottom = paint();
            combination::split(h, &[1; 48], &mut h1, &mut sigma2);
            combination::seed(h, &h1, rng, &mut work, &mut sigma2).unwrap();
            let (sk, pk) = Secret::new(h, &sigma2).unwrap();
            combination::fresh(h, &pk.hash, &h1, rng, &mut work, &mut fresh).unwrap();
            sk.consistency_test(h, &pk).unwrap();
            combination::combine(h, &pk.name, &h1[..h.p.kb], &h1, &vec![0; 48 + h.p.ct()]).unwrap();
            file.read_exact_at(&mut stack, bottom).unwrap();
            let used = SIZE - stack.iter().position(|&b| b != 0xa5).unwrap();
            println!("{:?}: {used} bytes of stack", h.cpu);
            assert!((1600..crate::sys::SCRUB / 4).contains(&used));
        }
    }
}
