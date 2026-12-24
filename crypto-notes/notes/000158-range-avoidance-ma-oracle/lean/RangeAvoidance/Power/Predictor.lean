import RangeAvoidance.Strings
import Shared.Algebra.Hamming

/-!
# Yao's predictor

If a test tells a list of strings from random strings, then it predicts some bit of these strings from the bits before.
The hybrid `splice i x z` has the first `i` bits of a string `x` of the list, and then random bits `z`.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Finset

variable {m M : ℕ}

/-- The guess of the test `D` at the bit `i` of `x`, with the coins `z`. It reads only the bits of `x` before `i`. -/
def guess (D : Str m → F2) (i : Fin m) (z x : Str m) : F2 := z i + D (splice i.val x z)

theorem cast_hammingNorm (x : Str M) : (hammingNorm x : ℝ) = ∑ k, ((x k).val : ℝ) := by
  rw [hammingNorm_eq_sum, Nat.cast_sum]
  exact sum_congr rfl fun k _ => congrArg _ ((by decide : ∀ b : F2, (if b = 0 then 0 else 1) = b.val) _)

/-- One step from hybrid to hybrid changes the acceptance by the bias of the guess. -/
theorem hybrid_step (D : Str m → F2) (i : Fin m) (x : Str m) :
    ((unif (Str m)).ex fun z => (D (splice (i.val + 1) x z)).val) - ((unif (Str m)).ex fun z => (D (splice i.val x z)).val) =
      (unif (Str m)).ex fun z => (x i + guess D i z x).val - 1 / 2 := by
  let φ (z : Str m) : ℝ := (D (splice (i.val + 1) x z)).val - (D (splice i.val x z)).val - ((x i + guess D i z x).val - 1 / 2)
  let flip : Str m := Pi.single i 1
  have same (z : Str m) (h : z i = x i) : splice i.val x z = splice (i.val + 1) x z := funext fun j => by
    rcases eq_or_ne j i with rfl | ne
    · simp [splice, h]
    · have := Fin.val_ne_of_ne ne
      exact if_congr (by omega) rfl rfl
  -- Changing the coin `i` changes the sign of `φ`.
  have odd (z : Str m) : φ (z + flip) = -φ z := by
    have later : splice (i.val + 1) x (z + flip) = splice (i.val + 1) x z := funext fun j => by
      by_cases h : j = i <;> simp [splice, flip, h]
    have here : (z + flip) i = z i + 1 := by simp [flip]
    have one := fun h => congrArg D (same z h)
    have other := fun h => congrArg D (same (z + flip) h)
    simp only [φ, guess, later, here, F2.cast_val] at other ⊢
    generalize D (splice (i.val + 1) x z) = a, D (splice i.val x z) = b, D (splice i.val x (z + flip)) = c, z i = u, x i = v
      at one other
    have cases : ∀ a b c u v : F2, (u = v → b = a) → (u + 1 = v → c = a) →
        2 * (if a = 1 then 1 else 0) + 1 = (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0) +
          (if v + (u + b) = 1 then 1 else 0) + (if v + (u + 1 + c) = 1 then 1 else 0 : ℕ) := by decide
    have := congrArg (Nat.cast : ℕ → ℝ) (cases a b c u v one other)
    simp only [Nat.cast_add, Nat.cast_mul, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at this
    linarith
  have mean := ex_unif_comp (law_add_right flip) φ
  rw [Law.ex_congr _ odd, Law.ex_neg] at mean
  rw [← sub_eq_zero, ← Law.ex_sub, ← Law.ex_sub]
  change (unif (Str m)).ex φ = 0
  linarith

/-- If every guess is wrong for half of the strings of a list, give or take `δ`, then the list fools the test. -/
theorem fools_of_unpredictable (D : Str m → F2) (X : Fin M → Str m) {δ : ℝ}
    (h : ∀ i z, |(hammingNorm fun k => X k i + guess D i z (X k) : ℝ) - M / 2| ≤ δ) :
    |(hammingNorm fun k => D (X k) : ℝ) - M * (unif (Str m)).pr (D · = 1)| ≤ m * δ := by
  let H (i : ℕ) : ℝ := ∑ k, (unif (Str m)).ex fun z => (D (splice i (X k) z)).val
  have step (i : Fin m) : |H (i.val + 1) - H i.val| ≤ δ := by
    simp only [H, ← sum_sub_distrib, hybrid_step]
    rw [← Law.ex_sum]
    refine Law.abs_ex_le_const _ fun z => le_trans (le_of_eq (congrArg _ ?_)) (h i z)
    rw [sum_sub_distrib, cast_hammingNorm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  have all : |H m - H 0| ≤ m * δ := by
    rw [← sum_range_sub, sum_range]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => step i).trans_eq (by simp))
  have first : H 0 = M * (unif (Str m)).pr (D · = 1) := by
    simp only [H, splice_zero, F2.cast_val, Law.pr_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have last : H m = hammingNorm fun k => D (X k) := by simp only [H, splice_all, Law.ex_const, cast_hammingNorm]
  exact first ▸ last ▸ all

end RangeAvoidance
