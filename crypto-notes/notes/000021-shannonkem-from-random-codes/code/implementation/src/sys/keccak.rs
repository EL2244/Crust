//! Keccak-f in AVX-512 assembly, in an order of instructions, found by timing, that keeps both vector ports busy.
use crate::scheme::keccak::{RATE, RC};
use core::arch::asm;

/// Byte moves that rotate each word by 8 and by 56 bits, then the round constants rotated by 0 to 7 bits.
#[repr(C, align(64))]
struct Fixed([[[u64; 2]; 4]; 2], [[u64; 24]; 8]);
static FIXED: Fixed = {
    let (mut t, mut n) = ([RC; 8], 0);
    while n < 192 {
        t[n / 24][n % 24] = RC[n % 24].rotate_left(n as u32 / 24);
        n += 1;
    }
    Fixed([[[0x0605_0403_0201_0007, 0x0e0d_0c0b_0a09_080f]; 4], [[0x0007_0605_0403_0201, 0x080f_0e0d_0c0b_0a09]; 4]], t)
};

/// The permutation on registers 0 to 24 of the kind $r, with $n words each. It reads FIXED at r11 and rax, and changes rcx and the other vector registers.
/// A round leaves the words in other registers, which the next one names in the new order.
macro_rules! permute { ($r:literal, $n:literal) => { concat!(r"
            .macro sum a,b,c; vpternlogq ", $r, r"\a,", $r, r"\b,", $r, r"\c,0x96; .endm
            .macro chi a,b,c; vpternlogq ", $r, r"\a,", $r, r"\b,", $r, r"\c,0xd2; .endm
            .macro rho a,b,n; .if \n%8; vprolq ", $r, r"\a,", $r, r"\b,\n; .else; vpshufb ", $r, r"\a,", $r, r"\b,[r11+\n/56*64]; .endif; .endm
            .macro dup a,b; vmovdqa64 ", $r, r"\a,", $r, r"\b; .endm
            .macro iota a,b; vpxorq ", $r, r"\a,", $r, r"\b,qword ptr [rax]{{1to", $n, r"}}; add rax,8; .endm
            .macro rounds left,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v,w,x,y,z,A,B,C,D,E,F
            dup \z,\r; dup \A,\p; dup \B,\q; dup \C,\o; sum \A,\u,\a; sum \B,\b,\l; sum \C,\t,\y; sum \B,\g,\v; dup \D,\i; rho \E,\B,1; sum \C,\e,\j
            sum \D,\x,\s; rho \F,\C,1; sum \D,\n,\d; sum \p,\C,\E; sum \a,\C,\E; sum \z,\m,\c; sum \A,\k,\f; sum \z,\h,\w; sum \x,\z,\F; sum \k,\C,\E; sum \f,\C,\E
            sum \u,\C,\E; rho \E,\z,1; sum \i,\z,\F; rho \u,\u,18; rho \C,\A,1; sum \s,\z,\F; sum \l,\A,\E; sum \o,\D,\C; sum \g,\A,\E; rho \l,\l,10; sum \n,\z,\F
            sum \d,\z,\F; sum \q,\A,\E; rho \o,\o,39; rho \n,\n,25; rho \f,\f,36; dup \F,\o; rho \x,\x,56; rho \z,\D,1; sum \j,\D,\C; rho \i,\i,55; sum \e,\D,\C
            rho \p,\p,41; sum \r,\B,\z; rho \e,\e,27; rho \d,\d,28; sum \t,\D,\C; sum \v,\A,\E; sum \b,\A,\E; rho \j,\j,20; rho \v,\v,2; sum \h,\B,\z; sum \w,\B,\z
            rho \r,\r,15; dup \E,\l; rho \g,\g,44; chi \E,\r,\x; sum \y,\D,\C; rho \q,\q,45; rho \b,\b,1; rho \k,\k,3; rho \t,\t,8; dup \C,\b; rho \s,\s,21
            sum \m,\B,\z; chi \x,\e,\f; rho \h,\h,6; dup \D,\j; chi \F,\p,\v; sum \c,\B,\z; rho \c,\c,62; rho \m,\m,43; chi \f,\l,\r; iota \z,\a; rho \y,\y,14
            chi \C,\h,\n; rho \w,\w,61; chi \r,\x,\e; chi \n,\t,\u; chi \z,\g,\m; chi \u,\b,\h; chi \v,\c,\i; chi \D,\k,\q; chi \q,\w,\d; chi \i,\o,\p; chi \d,\j,\k
            chi \m,\s,\y; chi \k,\q,\w; chi \y,\a,\g; chi \h,\n,\t; chi \t,\u,\b; chi \e,\f,\l; chi \p,\v,\c; chi \w,\d,\j; chi \c,\i,\o; chi \g,\m,\s; chi \s,\y,\a
            .if \left-1; rounds (\left-1),\z,\g,\m,\s,\y,\d,\D,\k,\q,\w,\C,\h,\n,\t,\u,\e,\f,\E,\r,\x,\c,\i,\F,\p,\v,\a,\o,\j,\l,\b,\B,\A; .endif
            .endm
            mov ecx,6
            .p2align 5
            2:
            rounds 4,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
            dup 1,6; dup 2,23; dup 6,29; dup 12,15; dup 15,8; dup 8,18; dup 18,9; dup 9,14; dup 14,13; dup 13,4; dup 4,16; dup 16,17; dup 17,22; dup 22,20; dup 20,19
            dup 19,24; dup 23,21; dup 21,3; dup 3,27; dup 24,5; dup 5,30
            dec ecx
            jnz 2b
            sub rax,192
            .irp m,sum,chi,rho,dup,iota,rounds; .purgem \m; .endr") }; }

/// Eight states, in straight-line code but for the count of rounds. All words are taken as rotated left by `turn` bits.
///
/// SAFETY: s can be read and written for 1600 bytes.
#[target_feature(enable = "avx512f,avx512bw")]
#[inline(never)]
pub(super) unsafe fn wide(s: *mut u8, turn: usize) {
    unsafe {
        asm!(
            r".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24; vmovdqu64 zmm\n,[rdi+64*\n]; .endr",
            permute!("zmm", 8),
            r".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24; vmovdqu64 [rdi+64*\n],zmm\n; .endr",
            in("rdi") s, in("r11") &FIXED.0, in("rax") &FIXED.1[turn], clobber_abi("sysv64"), options(nostack)
        )
    }
}
/// One state; see Lanes::sponge. Branches and addresses depend on the places and lengths of the arguments alone.
#[target_feature(enable = "avx512f,avx512bw,avx512vl")]
#[inline(never)]
pub(super) fn sponge(s: &mut [u64; 25], input: &[[u8; RATE]], out: &mut [[u8; RATE]]) {
    // SAFETY: rdx goes through the blocks of input, and then rsi through those of out.
    unsafe {
        asm!(
            r".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24; vmovq xmm\n,qword ptr [rdi+8*\n]; .endr",
            "jmp 4f",
            "3:",
            permute!("xmm", 2),
            "test r8,r8; jns 4f",
            r".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16; vmovq qword ptr [rsi+8*\n],xmm\n; .endr",
            "add rsi,136",
            "4:",
            "dec r8; js 5f",
            r".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16; vpxorq xmm\n,xmm\n,qword ptr [rdx+8*\n]{{1to2}}; .endr",
            "add rdx,136; jmp 3b",
            "5:",
            "dec r9; jns 3b",
            r".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24; vmovq qword ptr [rdi+8*\n],xmm\n; .endr",
            in("rdi") s, inout("rdx") input.as_ptr() => _, inout("r8") input.len() => _, inout("rsi") out.as_mut_ptr() => _, inout("r9") out.len() => _,
            in("r11") &FIXED.0, in("rax") &FIXED.1, clobber_abi("sysv64"), options(nostack)
        )
    }
}
