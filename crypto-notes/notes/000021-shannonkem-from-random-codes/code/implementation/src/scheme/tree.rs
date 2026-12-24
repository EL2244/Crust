//! The hash of a long public string, in eight stripes.
use super::keccak::xof_by;
use super::lanes::{Job, Lanes};
use crate::sys::fetch;

/// Output, d, id, prefix and string.
pub(crate) struct Tree<'a>(pub &'a mut [u8], pub u8, pub u8, pub &'a [u8], pub &'a [u8]);
impl Job for Tree<'_> {
    type Out = ();
    fn run<S: Lanes>(self, s: S) {
        let Tree(out, d, id, prefix, x) = self;
        let ((x, rest), mut end, mut leaves) = (x.as_chunks::<64>(), [[0; 64]; 2], [[[0; 8]; 8]; 8]);
        end[0][..rest.len()].copy_from_slice(rest);
        end[1].iter_mut().step_by(8).for_each(|x| *x = 0x1f);
        s.run(
            #[inline(always)]
            || {
                let (mut a, mut at) = ([s.zero(); 25], 1);
                a[0] = s.shl64(s.ld64(&[1, 2, 3, 4, 5, 6, 7, 8], 0), 16) | s.splat64(d as u64 | (id as u64) << 8);
                for x in [x, &end[rest.is_empty() as usize..]] {
                    for x in x {
                        if at == 17 {
                            s.keccak8(&mut a);
                            at = 0;
                        }
                        fetch(x.as_ptr() as usize + 64 * 18);
                        let mut w = [0; 8];
                        w.iter_mut().zip(x.as_chunks().0).for_each(|(w, x)| *w = u64::from_le_bytes(*x));
                        (a[at], at) = (a[at] ^ s.ld64(&w, 0), at + 1);
                    }
                }
                a[16] = a[16] ^ s.splat64(1 << 63);
                s.keccak8(&mut a);
                for i in 0..8 {
                    leaves.iter_mut().zip(s.to64(a[i])).for_each(|(o, x)| o[i] = x.to_le_bytes());
                }
            },
        );
        xof_by(s, out, d, &[&[id, 0, 0, 0, 0, 0, 0], prefix, leaves.as_flattened().as_flattened()]);
    }
}
