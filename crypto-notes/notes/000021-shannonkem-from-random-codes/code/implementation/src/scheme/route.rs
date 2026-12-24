//! Moving items to the left by secret distances, with public addresses.
//!
//! An array has PAD unused slots at each end, which keep arrays apart in the cache. An item moves by the distance in its
//! slot, one bit a stage, lowest bit first. Distances do not fall along the items, so two items meet only if they have the
//! same goal. A plan moves the distances and records one bit for each slot and stage; the record is then replayed on
//! another array.
use super::lanes::Lanes;

pub(crate) const PAD: usize = 16;

pub(crate) fn stages(n: usize) -> u32 {
    (n - 1).ilog2() + 1
}

#[inline(always)]
fn step<S: Lanes, const PLAN: bool>(s: S, x: S::V, y: S::V, b: u32, old: &u16, mask: &mut u16) -> S::V {
    if !PLAN {
        return s.blend(*old, x, y);
    }
    let (come, go) = (s.test(y, b), s.test(x, b));
    *mask = come;
    s.blend(come, s.blend(go, x, s.zero()), y)
}

/// Records the slots that receive an item, among the n slots after PAD; n is a power of two, at least 256. Empty slots hold
/// 0, before and after.
pub(crate) fn plan<S: Lanes>(s: S, x: &mut [u32], masks: &mut [u16], n: usize) {
    route::<S, true>(s, x, &[], masks, n)
}
/// Replays a record. Slots left behind keep a stale value.
pub(crate) fn apply<S: Lanes>(s: S, x: &mut [u32], masks: &[u16], n: usize) {
    route::<S, false>(s, x, masks, &mut [], n)
}
fn route<S: Lanes, const PLAN: bool>(s: S, x: &mut [u32], read: &[u16], write: &mut [u16], n: usize) {
    macro_rules! masks {
        ($n:literal, $at:expr) => {
            if PLAN {
                (&[0; $n], &mut write.as_chunks_mut::<$n>().0[$at])
            } else {
                (&read.as_chunks::<$n>().0[$at], &mut [0; $n])
            }
        };
    }
    s.run(
        #[inline(always)]
        || {
            let (x, top) = (x[PAD..PAD + n].as_chunks_mut::<16>().0, stages(n));
            // A pass does four stages, and the first also stages 0 to 3, which stay within neighboring vectors. It starts at the
            // end that items come from, and carries along what the next block needs of this one.
            for from in (4..top).step_by(4) {
                let mut near = [s.zero(); 4];
                macro_rules! near { ($v:expr, $g:expr; $($h:literal)*) => {
                let (old, new) = masks!(4, $g);
                $(let y = s.slide::<{ 1 << $h }>($v, near[$h]);
                (near[$h], $v) = ($v, step::<S, PLAN>(s, $v, y, $h, &old[$h], &mut new[$h]));)*
            }; }
                // blocks of 16 vectors, w apart
                let base = from.min(top - 4);
                let (w, blocks) = (1 << (base - 4), n >> (base + 4));
                for column in 0..w {
                    let mut carry = [s.zero(); 16];
                    for g in (0..blocks).rev() {
                        let (x, mut v) = (&mut x[16 * w * g + column..], [s.zero(); 16]);
                        for r in 0..16 {
                            v[r] = s.ld32(&x[r * w], 0);
                        }
                        macro_rules! along { ($($r:literal)*) => { if from == 4 { $(near!(v[$r], 16 * g + $r; 0 1 2 3);)* } }; }
                        along!(15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 0);
                        let (old, new) = masks!(64, from as usize * n / 1024 + column * blocks + g);
                        macro_rules! rows { ($b:expr; $($i:literal)*) => {
                        let (was, k) = (v, 1 << $b);
                        $(let (r, o) = ($i, ($i + k) % 16);
                        let y = if $i + k < 16 { was[o] } else { core::mem::replace(&mut carry[($i + 2 * k) % 16], was[o]) };
                        v[r] = step::<S, PLAN>(s, was[r], y, base + $b as u32, &old[16 * $b + r], &mut new[16 * $b + r]);)*
                    }; }
                        macro_rules! stage { ($($h:literal)*) => {$(
                        let b: usize = $h;
                        if base + b as u32 >= from {
                            rows!(b; 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15);
                        }
                    )*}; }
                        stage!(0 1 2 3);
                        for r in (0..16).rev() {
                            s.st32(&mut x[r * w], 0, v[r]);
                        }
                    }
                }
            }
        },
    )
}
