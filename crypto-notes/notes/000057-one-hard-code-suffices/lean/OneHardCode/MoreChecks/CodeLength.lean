import OneHardCode.Degree.Monomials
import OneHardCode.Objects.Code
import OneHardCode.Rules.Scale
import Shared.LinearAlgebra.GrowthTactic

/-!
# Why exponential hardness is enough

For hardness `2 ^ O(s)` the code has `O(s)` errors and a length that is a higher power of `s`. A tensor with `2 ^ O(s)` entries
then has only `d = o(s)` factors. So the errors have `2 ^ O(s)` subsets of size `d`, with a constant that does not depend on the
hardness.
-/

namespace OneHardCode
open Fintype Filter

/-- The usual bound on the number of small subsets, with powers of two. -/
theorem card_small_le_of_le_mul {ι : Type} [Fintype ι] [DecidableEq ι] {x m : ℕ} (pos : 0 < x) (le : card ι ≤ x * m) (d : ℕ) :
    card (Small ι d) ≤ x ^ d * 2 ^ (2 * m) := by
  have one : (1 : ℝ) ≤ x := by exact_mod_cast pos
  have base : (1 + (x : ℝ)⁻¹) ^ x ≤ 2 ^ 2 := Real.one_add_inv_pow_le_exp.trans (by linarith [Real.exp_one_lt_three])
  have bound : card (Small ι d) * (x : ℝ)⁻¹ ^ d ≤ (2 ^ 2) ^ m := calc
    _ ≤ (1 + (x : ℝ)⁻¹) ^ card ι := card_small_mul_pow_le (by positivity) (inv_le_one_of_one_le₀ one)
    _ ≤ (1 + (x : ℝ)⁻¹) ^ (x * m) := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) le
    _ ≤ _ := (pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) base m)
  rw [inv_pow, mul_inv_le_iff₀' (by positivity), ← pow_mul] at bound
  exact_mod_cast bound

/-- A code whose syndrome has `d` pieces of `a * 2 ^ l` bits, where `a ^ d > t ^ e` for `t = 2 ^ s`. -/
structure TensorCode (t e l N d a n r w : ℕ) (ε : ℝ) : Prop where
  hard : HardCode n r w ε
  covers : t ^ e < a ^ d
  rows : d * (a * 2 ^ l) ≤ r
  /-- There are hardly more monomials in the error than the tensor has entries. -/
  monomials : card (Small (Fin n) d) ≤ t ^ (e + 4)
  /-- Very few of them are 1. -/
  ones : ∀ A : Finset (Fin n), A.card ≤ w → card (Small A d) ≤ t ^ 3
  degree : d ≤ t
  long : a * 2 ^ l ≤ n
  products : (n + 1) ^ d ≤ t ^ N

/-- The family has such a code for every polynomial hardness in `t`. -/
theorem CodeFamily.tensorCode {C : ℕ} (h : CodeFamily C) (e l : ℕ) :
    ∃ N, Negligibly fun s ε => ∃ d a n r w, TensorCode (2 ^ s) e l N d a n r w ε := by
  refine ⟨(2 * C + 2) * (e + 1), .of_forall fun c => ?_⟩
  obtain ⟨k₀, h⟩ := eventually_atTop.1 h
  obtain ⟨D, hD⟩ : ∃ D, D = l + 2 + C + C * (c + 1) := ⟨_, rfl⟩
  have large : ∀ᶠ s : ℕ in atTop, k₀ < s ∧ C * (D * (e + 1) + l + 1) < Nat.log 2 s ∧ ((c + 1) * s) ^ C ≤ 2 ^ s := by growth
  refine large.mono fun s ⟨hs, large, short⟩ => ?_
  have security : s ≤ (c + 1) * s := Nat.le_mul_of_pos_left s c.succ_pos
  obtain ⟨B, lower, upper, hard⟩ := h ((c + 1) * s) (by omega)
  have below := Nat.pow_log_le_self 2 (x := s) (by omega)
  have above := Nat.lt_pow_succ_log_self one_lt_two s
  generalize Nat.log 2 s = m at large below above
  have two {x y : ℕ} : 2 ^ x ≤ 2 ^ y ↔ x ≤ y := Nat.pow_le_pow_iff_right one_lt_two
  replace upper : B ≤ s := two.1 (upper.trans short)
  replace lower : m * (C + 1) ≤ B * C :=
    two.1 (by rw [pow_mul, pow_mul]; exact (Nat.pow_le_pow_left (below.trans security) _).trans lower)
  have room : m + (D * (e + 1) + l + 1) < B := Nat.lt_of_mul_lt_mul_left (a := C) (by linarith)
  -- The code has `2 ^ B` checks, a piece has `2 ^ (α + l)` bits, and `α` exceeds every constant.
  obtain ⟨α, rfl⟩ : ∃ α, B = m + 1 + (α + l) := ⟨B - m - 1 - l, by omega⟩
  have wide : D * (e + 1) ≤ α := by omega
  have : D ≤ α := (Nat.le_mul_of_pos_right D e.succ_pos).trans wide
  obtain ⟨d, covers, tight⟩ : ∃ d, e * s < α * d ∧ α * d ≤ (e + 1) * s :=
    ⟨e * s / α + 1, Nat.lt_mul_div_succ _ (by omega), by linarith [Nat.mul_div_le (e * s) α, m.zero_le, l.zero_le]⟩
  have few {x} (le : x ≤ D) : x * d ≤ s := (Nat.mul_le_mul_right d le).trans
    (Nat.le_of_mul_le_mul_left (by linarith [Nat.mul_le_mul_right d wide] : (e + 1) * (D * d) ≤ (e + 1) * s) e.succ_pos)
  refine ⟨d, 2 ^ α, _, _, _, hard.mono (one_div_pow_le_one_div_pow_of_le one_le_two (Nat.mul_le_mul_right s c.le_succ)),
    ?_, ?_, ?_, fun A hA => ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul, ← pow_mul, mul_comm s]
    exact Nat.pow_lt_pow_right one_lt_two covers
  · rw [pow_add 2 (m + 1), pow_add 2 α]
    exact Nat.mul_le_mul_right _ (le_trans (by simpa using few (x := 1) (by omega)) above.le)
  · refine (card_small_le_of_le_mul (x := 2 ^ (α + (l + 1 + C))) (m := s) (by positivity)
      (le_trans (by rw [card_fin, ← pow_add, two]; omega) (Nat.mul_le_mul_left _ below)) d).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, two]
    linarith [few (x := l + 1 + C) (by omega)]
  · have weight : card A ≤ 2 ^ (C * (c + 1)) * s :=
      (card_coe A).trans_le (hA.trans ((mul_assoc _ _ _).symm.trans_le (Nat.mul_le_mul_right s Nat.lt_two_pow_self.le)))
    refine (card_small_le_of_le_mul (by positivity) weight d).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, two]
    linarith [few (x := C * (c + 1)) (by omega)]
  · exact le_trans (by simpa using few (x := 1) (by omega)) Nat.lt_two_pow_self.le
  · rw [← pow_add, two]
    omega
  · refine (Nat.pow_le_pow_left (Nat.pow_lt_pow_right one_lt_two (m := m + 1 + (α + l) + C) (n := (2 * C + 2) * α) ?_) d).trans ?_
    · linarith [Nat.mul_le_mul_left C (show l + 1 ≤ α by omega), Nat.zero_le (C * (c + 1))]
    · rw [← pow_mul, ← pow_mul, two]
      linarith [Nat.mul_le_mul_left (2 * C + 2) tight]

end OneHardCode
