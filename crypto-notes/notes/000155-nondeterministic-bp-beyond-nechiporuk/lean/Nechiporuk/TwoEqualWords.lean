import Nechiporuk.RankBound
import Nechiporuk.Models
import Shared.LinearAlgebra.Binomial
import Nechiporuk.Basic.Rates

/-!
# Two equal words (Theorems 5.1 and 1.1)

The block is one word. When the other `r = m - 1` words are the members of a set `S`, the subfunction accepts exactly `S`.
So `r` accepted inputs identify `S`, and `r` paths hold `r log m` bits.
-/

noncomputable section

namespace Nechiporuk

open Finset Real Filter

variable {K : Type} [Field K] {b : ℕ}

/-- The words other than `j` can be fixed so that the word `j` is accepted exactly if it lies in `S`. -/
theorem exists_subfunction_mem (j : Fin (2 ^ b)) {S : Finset (Word (2 * b))} (hS : #S = 2 ^ b - 1) :
    ∃ ρ, ∀ y : Word (2 * b), twoEqualWords b (combine {v | v.1 = j} ρ fun v => y v.2) ↔ y ∈ S := by
  let word : {i // i ≠ j} ≃ S := Fintype.equivOfCardEq (by simp [hS])
  refine ⟨fun v => if h : v.1 = j then false else (word ⟨v.1, h⟩).1 v.2, fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨i, i', ne, equal⟩
    by_cases hi : i = j <;> by_cases hi' : i' = j <;> simp [combine_apply, hi, hi', ← funext_iff] at equal
    · exact (ne (hi.trans hi'.symm)).elim
    · exact equal ▸ (word ⟨i', hi'⟩).2
    · exact equal ▸ (word ⟨i, hi⟩).2
    · exact (ne (Subtype.mk.inj (word.injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨i', hi'⟩) (Subtype.ext equal)))).elim
  · obtain ⟨⟨i, hi⟩, equal⟩ := word.surjective ⟨y, hy⟩
    exact ⟨i, j, hi, by simp [combine_apply, hi, equal]⟩

/-- There are at least `m^r` sets of `r ≤ m` words. -/
theorem le_logb_choose {r : ℕ} (hr : r ≤ 2 ^ b) : b * r ≤ logb 2 ((2 ^ (2 * b)).choose r) := by
  obtain rfl | pos := r.eq_zero_or_pos
  · simp
  have many : (2 : ℝ) ^ (b * r) ≤ (2 ^ (2 * b)).choose r := by
    refine le_trans ?_ (Nat.div_pow_le_choose (hr.trans (Nat.pow_le_pow_right two_pos (by omega))))
    rw [pow_mul]
    gcongr
    rw [le_div_iff₀ (by exact_mod_cast pos), two_mul, pow_add]
    exact_mod_cast Nat.mul_le_mul_left _ hr
  simpa using logb_le_logb_of_le one_lt_two (by positivity) many

/-- **Many edges read each word.** -/
theorem le_reads_word (P : ArithmeticProgram K _) (computes : ∀ x, P.value x ≠ 0 ↔ twoEqualWords b x) (j : Fin (2 ^ b)) :
    0.27 * b * √(2 ^ b - 1 : ℕ) - 1 ≤ P.reads {v | v.1 = j} := by
  let Sets := {S : Finset (Word (2 * b)) // #S = 2 ^ b - 1}
  choose ρ accepts using fun S : Sets => exists_subfunction_mem j S.2
  let member (S : Sets) : Fin (2 ^ b - 1) ≃ S.1 := Fintype.equivOfCardEq (by simp [S.2])
  refine le_trans ?_ <| P.le_reads_of_identifies computes _ ρ (fun S i v => (member S i).1 v.2)
    (fun S i => (accepts S _).2 (coe_mem _)) fun S S' all => ?_
  · rw [edgesNeeded, Fintype.card_fin, mul_div_assoc, mul_assoc, ← div_sqrt (x := (2 ^ b - 1 : ℕ)), ← mul_div_assoc (b : ℝ),
      div_sqrt]
    gcongr
    simpa [Sets] using le_logb_choose (Nat.sub_le (2 ^ b) 1)
  · have sub : S'.1 ⊆ S.1 := fun y hy => by
      simpa using (accepts S _).1 (all ((member S').symm ⟨y, hy⟩))
    exact (eq_of_subset_of_card_le sub (by rw [S.2, S'.2])).ge

/-- **Theorem 5.1.** The words are disjoint blocks. -/
theorem two_equal_words_exactly : TwoEqualWordsExactly := fun K _ b => le_AP fun P computes => by
  simpa using P.card_mul_le_size (fun j => {v | v.1 = j}) (fun _ _ _ h h' => h.symm.trans h') (le_reads_word P computes)

/-- With `n = 2 m b`, the exact bound is of order n^(3/2) / √(log n). -/
theorem improvedRate_words_le (hb : 15 ≤ b) :
    1 / 20 * improvedRate (2 ^ b * (2 * b)) ≤ 2 ^ b * (0.27 * b * √(2 ^ b - 1) - 1) := by
  have large : (15 : ℝ) ≤ b := by exact_mod_cast hb
  have two : (2 : ℝ) ≤ 2 ^ b := le_self_pow₀ one_le_two (by omega)
  have logarithm : b ≤ logb 2 (2 ^ b * (2 * b)) := by
    simpa using logb_le_logb_of_le (x := 2 ^ b) one_lt_two (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith : (1 : ℝ) ≤ 2 * b))
  generalize (2 : ℝ) ^ b = m at *
  have root : √(2 * m) ≤ 2 * √(m - 1) := sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, sq_sqrt] <;> linarith⟩
  have one : 1 ≤ √(m - 1) := one_le_sqrt.2 (by linarith)
  have b0 : (0 : ℝ) < b := by linarith
  have m0 : 0 < m := by linarith
  calc 1 / 20 * improvedRate (m * (2 * b)) ≤ 1 / 20 * ((m * (2 * b)) ^ (3 / 2 : ℝ) / √b) := by unfold improvedRate; gcongr
    _ = m * (b / 10 * √(2 * m)) := by
      rw [rpow_three_halves (by positivity), ← mul_assoc m, sqrt_mul (by positivity), mul_comm m 2]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) m0.le

/-- **Theorem 1.1.** A nondeterministic program is an arithmetic program over ℚ, and a parity program is one over F₂. -/
theorem two_equal_words_are_hard : TwoEqualWordsAreHard := by
  refine ⟨1 / 20, by norm_num, (eventually_ge_atTop 15).mono fun b hb G hG computes => ?_⟩
  have bound (K : Type) [Field K] : 1 / 20 * improvedRate (numVariables (twoEqualWords b)) ≤ AP K (twoEqualWords b) := by
    simpa [numVariables] using (improvedRate_words_le hb).trans (two_equal_words_exactly K b)
  obtain nondeterministic | parity := computes
  · exact (bound ℚ).trans (Nat.cast_le.2 ((AP_rat_le_NBP _).trans (NBP_le hG nondeterministic)))
  · exact (bound (ZMod 2)).trans (Nat.cast_le.2 ((AP_two_eq_ParityBP _).trans_le (ParityBP_le hG parity)))

end Nechiporuk
