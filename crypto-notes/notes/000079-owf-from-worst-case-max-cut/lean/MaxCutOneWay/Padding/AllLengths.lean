import MaxCutOneWay.Background.Exponential
import MaxCutOneWay.Background.Resize
import Shared.Complexity.Math.Roots

/-!
# A function on all lengths

Suppose that the inputs and outputs of `f N` have at most `N ^ e` bits. On a string of `n` bits we apply `f N` with
`N = ⌊n ^ (1 / e)⌋`, and say that the length `n` *belongs to* `N`. The result is padded to `n` bits, which serves the
purpose of the prefix `1ⁿ0` in the paper.

We will prove security against the cost `2 ^ n ^ δ` for `δ = 1 / (2 e)`. In terms of `N` this is `2 ^ √N`, which is
below every exponential.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter

variable {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] {e : ℕ}

/-- The padded function, on strings of `n` bits. -/
def onAllLengths [∀ N, AllBits (X N)] (f : ∀ N, X N → Y N) (e n : ℕ) (z : Str n) : Str n :=
  resize (Str n) (f (e.nthRoot n) (resize _ z))

variable (X Y e) in
/-- Inputs and outputs fit in `N ^ e` bits. -/
structure FitIn : Prop where
  pos : 0 < e
  faithful : ∀ N, WrittenFaithfully (Y N)
  short : ∀ᶠ N in atTop, Written.length (X N) ≤ N ^ e ∧ Written.length (Y N) ≤ N ^ e

/-- Large lengths belong to large `N`. -/
theorem eventually_nthRoot (pos : 0 < e) {p : ℕ → ℕ → Prop} (h : ∀ᶠ N in atTop, ∀ n, e.nthRoot n = N → p N n) :
    ∀ᶠ n in atTop, p (e.nthRoot n) n :=
  let ⟨N₀, large⟩ := eventually_atTop.1 h
  (eventually_ge_atTop (N₀ ^ e)).mono fun n le => large _ ((Nat.le_nthRoot_iff pos.ne').2 le) n rfl

/-- An attacker at any of the lengths that belong to `N` inverts `f N`. -/
theorem FitIn.inversion_eq [∀ N, Finite (X N)] [∀ N, Nonempty (X N)] [∀ N, AllBits (X N)] (fit : FitIn X Y e)
    (f : ∀ N, X N → Y N) : ∀ᶠ N in atTop, ∀ n, e.nthRoot n = N → ∀ A : Str n → Law (Str n),
      inversion (onAllLengths f e n) A =
        inversion (f N) fun y => (A (resize (Str n) y)).map fun z => resize (X N) z := by
  refine fit.short.mono ?_
  rintro _ ⟨input, output⟩ n rfl A
  have room := (Nat.pow_nthRoot_le (a := n) (.inl fit.pos.ne')).trans (length_str n).ge
  exact inversion_resize (f _) (fit.faithful _) (input.trans room) (output.trans room) A

/-! ## The cost `2 ^ n ^ δ` -/

/-- The exponent `δ = 1 / (2 e)` turns `n` into `√N`. -/
theorem exists_power_eq_sqrt (pos : 0 < e) : ∃ δ > (0 : ℝ), ∀ n : ℕ, ⌊(n : ℝ) ^ δ⌋₊ = (e.nthRoot n).sqrt := by
  have degree : (0 : ℝ) < (2 * e : ℕ) := Nat.cast_pos.2 (by omega)
  refine ⟨_, inv_pos.2 degree, fun n => eq_of_forall_le_iff fun i => ?_⟩
  rw [Nat.le_floor_iff (Real.rpow_nonneg n.cast_nonneg _),
    Real.le_rpow_inv_iff_of_pos i.cast_nonneg n.cast_nonneg degree, Real.rpow_natCast, ← Nat.cast_pow, Nat.cast_le,
    Nat.le_sqrt', Nat.le_nthRoot_iff pos.ne', pow_mul]

/-- This cost is above every polynomial in `n`, -/
theorem pow_le_two_pow_power {δ : ℝ} (pos : 0 < δ) (c : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ c ≤ 2 ^ ⌊power δ n⌋₊ := by
  unfold power
  growth

open Exponential in
/-- and below every exponential in `N`. -/
theorem small_two_pow_sqrt : Small fun N => 2 ^ N.sqrt := by
  refine ⟨le_rfl, fun ε (pos : 0 < ε) => ?_⟩
  filter_upwards [show ∀ᶠ N : ℕ in atTop, (N.sqrt : ℝ) ≤ ε * N by growth] with N le
  rw [scale_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two le

end MaxCutOneWay
