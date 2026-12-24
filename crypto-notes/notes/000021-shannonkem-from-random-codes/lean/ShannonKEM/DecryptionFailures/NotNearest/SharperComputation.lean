import ShannonKEM.DecryptionFailures.OneBlock.Computation
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Computation
/-! This file defines the checks `certZ` and `cert3E`, which work on packed tables and serve to
bound the probability that another polynomial is at least as close to the received strings as the
correct one. The computation includes a factor that accounts for the other pairs of symbols that
contain a given symbol. -/
noncomputable section
namespace ShannonKEM.Slots.InnerBlock
open NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics ReedSolomon
/-- For `i < N`, digit `i` of `upto M N` is the number of bit strings of length `M` and weight at
most `i`. Each digit has `M + 1` bits. -/
def upto (M N : ℕ) : ℕ := (V.take ⟨(1 + 2 ^ (M + 1)) ^ M * Packed.U ⟨M + 1, 1, N, 0, 0⟩, 2 ^ M⟩ ((M + 1) * N)).x
/-- The entries of `ks`, divided by `2 ^ z`, are weights placed at `t0 + 1`, `t0 + 2`, and so on.
This checks, for `t0 < t ≤ clip`, that the sum of the weights beyond `t` bounds the probability that
no pair of symbols containing a given symbol is at distance less than `t`. -/
def certZ (G b l u lo clip z t0 : ℕ) (ks : List ℕ) : Bool := force (G * l) fun M => force ((G - 1) * l) fun M' => force (upto M clip) fun x => force (upto M' clip) fun x' =>
  force (G * 2 ^ (u - b)) fun n => decide (0 < G ∧ lo ≤ t0 ∧ u ≤ 2 * b ∧ 2 ^ z ≤ ns (ks.getD · 0) ks.length) && Checks.upto (fun j => force (dig (M + 1) x (t0 + j)) fun c =>
    (2 ^ z * (2 * (2 ^ M * 2 ^ M) + 2 ^ u * (2 ^ u * (c * c) + n * (2 ^ l * ns (fun v => force (dig (M' + 1) x' (t0 + j - v)) fun c' => chF l v * (c' * c')) (l + 1))))).ble
      (2 * (2 ^ M * 2 ^ M) * ns (fun i => cond (j.blt i) (ks.getD i 0) 0) ks.length + 2 ^ z * (2 * ((2 ^ u - 2 * n) * (c * 2 ^ M))))) (clip - t0)
/-- The sum of `n` packed tables. -/
def vs (f : ℕ → V) (n : ℕ) : V := n.rec ⟨0, 0⟩ fun i z => z.add (f i)
/-- Digit `y` of `own B t n κ a` is the sum over `i < n` of `κ i` times digit `min y (t + i)` of
`a`. The next definition, `zero`, takes digit `y - (d + 1 - (t + i))` of `a` instead. -/
def own (B t n : ℕ) (κ : ℕ → ℕ) (a : V) : V := fv (a.shr (B * t)) fun p => ((a.take (B * t)).mul (ns κ n)).add
  ((vs (fun i => ((p.take (B * i)).add ((V.conv B 1 (p.shr (B * i)) (Packed.one ⟨B, 1, n, 0, 0⟩)).shl (B * i))).mul (κ i)) n).shl (B * t))
/-- The weighted sum for the case in which it is the symbol 0 that has no closer inner message. -/
def zero (B t n : ℕ) (κ : ℕ → ℕ) (d : ℕ) (a : V) : V := vs (fun i => (a.shl (B * (d + 1 - (t + i)))).mul (κ i)) n
/-- The contribution of the noise weight `d` to the distribution function of the difference of
metrics, with the sharper factor. -/
def sideE (k : NoiseLaw.Packed) (clip β t n : ℕ) (κ : ℕ → ℕ) (d : ℕ) (x : Line) : V :=
  side k clip (2 * clip) 1 β d {x with a := fv (own k.b t n κ x.a) fun p => cond (t.ble d) (pick k (d + 2) (zero k.b t n κ d x.a) p) p}
/-- The check for the first polynomial: add these contributions over all noise weights, and walk
over the blocks. -/
def cert3E (P : Level) (n e : ℕ) (w : Win) (v : Hint) (z t0 : ℕ) (ks : List ℕ) (δ : ℚ) (X : List Line) : Bool := decide (P.lo ≤ w.d0 ∧ w.d1 = P.clip ∧ w.d0 ≤ w.d1 ∧ 0 < w.B ∧ P.clip ≤ t0 + ks.length) &&
  acc (sideE (v.box w.B P.clip) P.clip (2 ^ (32 + z)) (t0 + 1) ks.length fun i => (2 ^ 32 / (2 ^ P.h - 1) + 1) * ks.getD i 0) (stroll (v.box w.B P.clip) P n e (32 + z + w.S) v δ) X w.d0 ⟨0, 0⟩
end ShannonKEM.Slots.InnerBlock
