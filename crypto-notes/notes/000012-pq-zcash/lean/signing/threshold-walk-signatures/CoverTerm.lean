import Params
import Mathlib.Algebra.BigOperators.Fin
open Finset
set_option linter.deprecated false
namespace Threshold
open Walk

open Classical in
/-- Probability that q uniform paths, each an instance and n further digits, meet every node of class Z on the
path (b, y): for each instance layer i of class Z some path lies in instance b and agrees with y on the window at i. -/
noncomputable def classProb (M q n w ψ Z : ℕ) (b : Fin M) (y : Fin n → Fin 4) : ℝ :=
  ((univ.filter fun s : (Fin q → Fin M) × (Fin q → Fin n → Fin 4) =>
      ∀ i ≤ n, i % ψ = Z → ∃ k, s.1 k = b ∧ Match y w i (s.2 k)).card : ℝ)
    / Fintype.card ((Fin q → Fin M) × (Fin q → Fin n → Fin 4))

/-- the layers 0, o, o + ψ, o + 2ψ, .. -/
def layers (o ψ k : ℕ) : ℕ := if k = 0 then 0 else o + ψ * (k - 1)

lemma layers_mono (o ψ) : Monotone (layers o ψ) := by
  intro k l h; unfold layers
  split_ifs <;> first | omega | exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

lemma cover_le (M q n w : ℕ) (j : ℕ → ℕ) (K R : ℕ) (h0 : j 0 = 0) (hm : Monotone j) (hK : j K ≤ n)
    (hR : R ≤ q + 1) (b y) :
    coverProb 4 M q n w j K b y ≤ ((tot' 4 M q w j K R / ((M ^ q : ℕ) : ℚ) : ℚ) : ℝ) := by
  have h := cover_bound_instances (ι := Fin q) w j h0 hm K hK b y
  rw [← tot_eq _ _ _ _ _ _ _ b.pos hR]
  unfold coverProb
  refine le_trans (by convert h) ?_
  simp only [Fintype.card_fin]
  unfold tot
  rw [Rat.cast_div, Rat.cast_sum, sum_div, Rat.cast_natCast, Nat.cast_pow]
  refine sum_le_sum fun r _ => ?_
  rw [← Nat.choose_eq_descFactorial_div_factorial, Rat.cast_mul, Rat.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, mul_div_right_comm _ (Rat.cast _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs
  · rw [bnd_cast]; push_cast; exact min_le_right _ _
  · push_cast; exact min_le_left _ _

lemma class_le (M q n w ψ Z o K R : ℕ) (hK1 : 1 ≤ K) (ho : o % ψ = Z) (hK : layers o ψ K ≤ n)
    (hR : R ≤ q + 1) (b y) :
    classProb M q n w ψ Z b y ≤ ((tot' 4 M q w (layers o ψ) K R / ((M ^ q : ℕ) : ℚ) : ℚ) : ℝ) := by
  refine le_trans ?_ (cover_le M q n w _ K R rfl (layers_mono o ψ) hK hR b y)
  unfold classProb coverProb
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun s hs => ?_)) (by positivity)
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  have pos : ∀ k, 1 ≤ k → k ≤ K → ∃ i, s.1 i = b ∧ Match y w (layers o ψ k) (s.2 i) := fun k h1 hk =>
    hs _ ((layers_mono o ψ hk).trans hK) (by
      unfold layers; rw [if_neg (by omega), Nat.add_mul_mod_self_left, ho])
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | h1
  · obtain ⟨i, hi, _⟩ := pos 1 le_rfl hK1
    exact ⟨i, hi, fun p _ hp => absurd hp (by simp [layers])⟩
  · exact pos k h1 hk

/-- 2-of-3 at (L, h, w, g) = (96, 2, 6, 12) and q = 2^11: the cover term, summed over the three classes with any
target for each, is at most 2^-139. -/
theorem cover_term_triangle (b : Fin 3 → Fin 16) (y : Fin 3 → Fin 93 → Fin 4) :
    (∑ Z : Fin 3, classProb 16 2048 93 6 3 Z (b Z) (y Z)) / 2 ^ 12 ≤ 1 / 2 ^ 139 := by
  have h0 := class_le 16 2048 93 6 3 0 3 31 400 (by decide) rfl (by decide) (by decide +kernel) (b 0) (y 0)
  have h1 := class_le 16 2048 93 6 3 1 1 31 400 (by decide) rfl (by decide) (by decide +kernel) (b 1) (y 1)
  have h2 := class_le 16 2048 93 6 3 2 2 31 400 (by decide) rfl (by decide) (by decide +kernel) (b 2) (y 2)
  have c : tot' 4 16 2048 6 (layers 3 3) 31 400 / ((16 ^ 2048 : ℕ) : ℚ)
      + tot' 4 16 2048 6 (layers 1 3) 31 400 / ((16 ^ 2048 : ℕ) : ℚ)
      + tot' 4 16 2048 6 (layers 2 3) 31 400 / ((16 ^ 2048 : ℕ) : ℚ) ≤ 1 / 2 ^ 127 := by decide +kernel
  have c' := (Rat.cast_le (K := ℝ)).2 c
  rw [Rat.cast_add, Rat.cast_add, show (((1 / 2 ^ 127 : ℚ)) : ℝ) = 1 / 2 ^ 127 by push_cast; rfl] at c'
  rw [Fin.sum_univ_three, div_le_iff₀ (by positivity), show (1:ℝ) / 2 ^ 139 * 2 ^ 12 = 1 / 2 ^ 127 by norm_num]
  exact le_trans (add_le_add (add_le_add h0 h1) h2) c'

/-- 3-of-5 from the square at the same parameters and q = 3 * 2^10: ten times the cover term is at most 2^-150. -/
theorem cover_term_square (b : Fin 2 → Fin 16) (y : Fin 2 → Fin 93 → Fin 4) :
    10 * ((∑ Z : Fin 2, classProb 16 3072 93 6 2 Z (b Z) (y Z)) / 2 ^ 12) ≤ 1 / 2 ^ 150 := by
  have h0 := class_le 16 3072 93 6 2 0 2 46 500 (by decide) rfl (by decide) (by decide +kernel) (b 0) (y 0)
  have h1 := class_le 16 3072 93 6 2 1 1 47 500 (by decide) rfl (by decide) (by decide +kernel) (b 1) (y 1)
  have c : tot' 4 16 3072 6 (layers 2 2) 46 500 / ((16 ^ 3072 : ℕ) : ℚ)
      + tot' 4 16 3072 6 (layers 1 2) 47 500 / ((16 ^ 3072 : ℕ) : ℚ) ≤ 1 / (10 * 2 ^ 138) := by decide +kernel
  have c' := (Rat.cast_le (K := ℝ)).2 c
  rw [Rat.cast_add, show (((1 / (10 * 2 ^ 138) : ℚ)) : ℝ) = 1 / (10 * 2 ^ 138) by push_cast; rfl] at c'
  have s := le_trans (add_le_add h0 h1) c'
  rw [Fin.sum_univ_two]
  calc 10 * ((classProb 16 3072 93 6 2 0 (b 0) (y 0) + classProb 16 3072 93 6 2 1 (b 1) (y 1)) / 2 ^ 12)
      ≤ 10 * ((1 / (10 * 2 ^ 138)) / 2 ^ 12) := by gcongr
    _ = 1 / 2 ^ 150 := by norm_num

#print axioms cover_term_triangle
#print axioms cover_term_square
end Threshold
