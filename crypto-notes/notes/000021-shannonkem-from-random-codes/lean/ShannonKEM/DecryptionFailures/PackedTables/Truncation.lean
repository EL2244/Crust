import ShannonKEM.DecryptionFailures.PackedTables.Digits
/-! This file defines operations on tables that are packed into the digits of one natural number:
truncation (`V.take`), convolution with a truncated table (`V.conv`), and repeated convolution
(`V.rows`). It also defines the check `Packed.walk`, which repeatedly convolves a table with upward
rounding, accumulates a weighted sum of one entry from each step, and applies a given test to that
sum. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Packed ShannonKEM.Tables.Metrics
/-- Keep the `n` lowest bits. -/
def V.take (u : V) (n : ℕ) : V := ⟨u.x &&& (1 <<< n - 1), u.c⟩
/-- Convolve the first `n` entries of `u` with `v`, by one multiplication. -/
def V.conv (b n : ℕ) (u v : V) : V := ⟨(u.take (b * n)).x * v.x, n * (u.c * v.c) + u.c⟩
/-- Convolve `v` with `u`, `G` times. -/
def V.rows (b n : ℕ) (u v : V) (G : ℕ) : V := G.rec v fun _ z => V.conv b n u z
/-- The table of ones. -/
def Packed.one (k : Packed) : V := ⟨k.U, 1⟩
/-- Each step of `Packed.walk` accounts for one more inner block with a wrong symbol. -/
def Packed.walk (k : Packed) (M nd n2 L0 : ℕ) (cf : ℕ → ℕ) (d : V) (fin : ℕ → Bool) (j : ℕ) : ℕ → ℕ → V → Bool :=
  j.rec (fun _ z _ => fin z) fun _ go w z v => force (z + cf w * dig k.b v.x L0) fun z => force (w + 1) fun w =>
    (fun X => force (X.x >>> k.c + (k.one.take (k.b * n2)).x) fun x => k.le X ((k.cut (k.c + 1) x).mul (2 ^ k.c)) && go w z (k.cut (k.c + 1) x))
    ((((V.conv k.b nd d (v.add (((k.one.take (k.b * M)).mul (2 ^ k.c)).shl (k.b * n2)))).shr (k.b * M)).take (k.b * n2)).add ((k.one.take (k.b * n2)).mul (2 ^ k.c * dig k.b v.x 0)))
end ShannonKEM.NoiseLaw
