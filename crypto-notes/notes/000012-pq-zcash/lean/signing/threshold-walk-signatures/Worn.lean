import CoverTerm
import Mathlib.Analysis.Complex.ExponentialBounds
/- The other side of the cover term: a lower bound, and the graph worn out. -/
open Finset
namespace Threshold
open Walk

open Classical in
lemma match_card {n : ℕ} (y : Fin n → Fin 4) (w i : ℕ) :
    4 ^ n ≤ #{x : Fin n → Fin 4 | Match y w i x} * 4 ^ w := by
  have e : ({x | Match y w i x} : Finset (Fin n → Fin 4))
      = Fintype.piFinset fun p => if i - w ≤ p.val ∧ p.val < i then {y p} else univ := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset, and_iff_right (mem_univ x)]
    refine forall_congr' fun p => ?_
    split_ifs with h
    · simp [h]
    · exact iff_of_true (fun a b => absurd ⟨a, b⟩ h) (mem_univ _)
  have c : #{p : Fin n | i - w ≤ p.val ∧ p.val < i} ≤ w :=
    (card_le_card_of_injOn (t := Ico (i - w) i) Fin.val (fun p hp => by simpa using hp)
      Fin.val_injective.injOn).trans (by rw [Nat.card_Ico]; omega)
  rw [e, Fintype.card_piFinset]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) c))
  rw [← prod_const, prod_filter, ← prod_mul_distrib]
  rw [prod_congr rfl (g := fun _ => 4) fun p _ => by split_ifs <;> simp]
  simp

open Classical in
lemma miss_le (M q n w i : ℕ) (b : Fin M) (y : Fin n → Fin 4) :
    (#{s : (Fin q → Fin M) × (Fin q → Fin n → Fin 4) | ¬ ∃ k, s.1 k = b ∧ Match y w i (s.2 k)} : ℝ)
      ≤ (1 - 1 / (M * 4 ^ w)) ^ q * Fintype.card ((Fin q → Fin M) × (Fin q → Fin n → Fin 4)) := by
  let g : Finset (Fin M × (Fin n → Fin 4)) := {b} ×ˢ univ.filter (Match y w i)
  have e : #{s : (Fin q → Fin M) × (Fin q → Fin n → Fin 4) | ¬ ∃ k, s.1 k = b ∧ Match y w i (s.2 k)}
      = #(Fintype.piFinset fun _ : Fin q => gᶜ) :=
    card_equiv (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin M) fun _ => Fin n → Fin 4).symm fun s => by
      simp [g, Equiv.arrowProdEquivProdArrow, eq_comm (a := b), imp_not_comm]
  have hM : (0 : ℝ) < M := by exact_mod_cast b.pos
  have h : (4 : ℝ) ^ n ≤ #g * 4 ^ w := by
    simp only [g, card_product, card_singleton, one_mul]; exact_mod_cast match_card y w i
  have c : (#gᶜ : ℝ) = M * 4 ^ n - #g := by
    rw [card_compl, Nat.cast_sub (card_le_univ g)]; simp
  rw [e, Fintype.card_piFinset, prod_const, card_fin, Nat.cast_pow,
    show (Fintype.card ((Fin q → Fin M) × (Fin q → Fin n → Fin 4)) : ℝ) = (M * 4 ^ n) ^ q by simp [mul_pow], ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ q
  have : (1 : ℝ) / (M * 4 ^ w) * (M * 4 ^ n) ≤ #g := by
    rw [show (1 : ℝ) / (M * 4 ^ w) * (M * 4 ^ n) = 4 ^ n / 4 ^ w by field_simp, div_le_iff₀ (by positivity)]; exact h
  rw [c]; linarith

/-- Each node of the class is missed by all q paths with probability at most (1 - 1/(M 4^w))^q, so by the union bound classProb is at least 1 - k·(1 - 1/(M 4^w))^q, where k is the number of i ≤ n with i % ψ = Z. -/
theorem class_ge (M q n w ψ Z : ℕ) (b : Fin M) (y : Fin n → Fin 4) :
    1 - #{i ∈ range (n + 1) | i % ψ = Z} * (1 - 1 / (M * 4 ^ w : ℝ)) ^ q ≤ classProb M q n w ψ Z b y := by
  classical
  have : Nonempty (Fin M) := ⟨b⟩
  have pos : (0 : ℝ) < Fintype.card ((Fin q → Fin M) × (Fin q → Fin n → Fin 4)) := by exact_mod_cast Fintype.card_pos
  unfold classProb
  rw [le_div_iff₀ pos]
  set T := univ.filter fun s : (Fin q → Fin M) × (Fin q → Fin n → Fin 4) =>
    ∀ i ≤ n, i % ψ = Z → ∃ k, s.1 k = b ∧ Match y w i (s.2 k)
  have sub : Tᶜ ⊆ ({i ∈ range (n + 1) | i % ψ = Z} : Finset ℕ).biUnion
      fun i => {s | ¬ ∃ k, s.1 k = b ∧ Match y w i (s.2 k)} := fun s hs => by
    simp only [T, mem_compl, mem_filter, mem_univ, true_and, not_forall] at hs
    obtain ⟨i, a, c, d⟩ := hs
    exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), c⟩, mem_filter.2 ⟨mem_univ _, d⟩⟩
  have a : (#Tᶜ : ℝ) ≤ _ := Nat.cast_le.2 ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at a
  have c := a.trans (sum_le_sum fun i _ => by convert miss_le M q n w i b y)
  rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ T)] at c
  convert_to _ ≤ (#T : ℝ)
  linarith

/-- At the main parameters and q = 2^20, all 94 instance nodes of any path are open except with probability 94 * 2^-23. -/
theorem worn_out (b : Fin 16) (y : Fin 93 → Fin 4) : 1 - 94 / 2 ^ 23 ≤ classProb 16 (2 ^ 20) 93 6 1 0 b y := by
  refine le_trans ?_ (class_ge _ _ _ _ _ _ b y)
  have e : (1 - 1 / ((16 : ℕ) * 4 ^ 6 : ℝ)) ^ 2 ^ 20 ≤ 1 / 2 ^ 23 := by
    refine (pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _).trans ?_
    rw [← Real.exp_nat_mul, show ((2 ^ 20 : ℕ) : ℝ) * -(1 / ((16 : ℕ) * 4 ^ 6)) = -((16 : ℕ) * 1) by norm_num,
      Real.exp_neg, Real.exp_nat_mul, one_div]
    exact inv_anti₀ (by positivity) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 16))
  rw [filter_true_of_mem fun i _ => Nat.mod_one i, card_range]
  generalize (1 - 1 / ((16 : ℕ) * 4 ^ 6 : ℝ)) ^ 2 ^ 20 = t at e
  push_cast; linarith

#print axioms class_ge
#print axioms worn_out
end Threshold
