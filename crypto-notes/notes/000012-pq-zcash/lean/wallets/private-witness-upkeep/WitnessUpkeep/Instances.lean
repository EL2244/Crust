import WitnessUpkeep.ArchiveBarrier
import WitnessUpkeep.FilterLowerBound
/-! An instance of Worlds at any size, and a ledger without privacy that keeps one bit. -/
open Finset Real
open scoped Classical
set_option linter.unusedSectionVars false
namespace WitnessUpkeep.RetainedStateBound

/-- The page's example: n uniform nullifiers (prefix, rest). The ledger keeps the set of prefixes and rejects a nullifier whose prefix is in it. -/
noncomputable def prefix_worlds (P Q : Type) [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q] (n : ℕ) :
    Worlds Unit {s : Finset P // #s ≤ n} (P × Q) (P × Q) n (n / Fintype.card P) 0 0 where
  μ _ := 1
  ν _ _ := (Fintype.card (P × Q) : ℝ)⁻¹
  κ _ _ _ _ := (Fintype.card (P × Q) : ℝ)⁻¹
  κ' _ _ _ _ _ := (Fintype.card (P × Q) : ℝ)⁻¹
  tx _ k _ _ u := if k = u then 1 else 0
  St _ y := ⟨univ.image fun j => (y j).1, card_image_le.trans (by simp)⟩
  Rej _ σ k := k.1 ∈ σ.1
  μ0 := by simp
  μ1 := by simp
  ν0 _ _ := by positivity
  κ0 _ _ _ _ := by positivity
  κ1 _ _ _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  κc _ _ _ _ _ := rfl
  κ'1 _ _ _ _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  κ'c _ _ _ _ _ _ := rfl
  tx0 _ _ _ _ _ := by split <;> simp
  tx1 := by simp
  txc _ _ _ _ _ _ := rfl
  before _ _ _ _ := rfl
  slot := by simp
  burn := by
    have hP : (0:ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
    have hQ : (0:ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
    rw [Fintype.sum_unique]
    refine (sum_le_sum (g := fun _ => (∏ _j : Fin n, (Fintype.card (P × Q) : ℝ)⁻¹) * (n / Fintype.card P)) fun y _ => ?_).trans
      (by rw [← sum_mul, sum_unif, one_mul])
    rw [one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : (univ.filter fun k : P × Q => k.1 ∈ univ.image fun j => (y j).1) = (univ.image fun j => (y j).1) ×ˢ univ := by
      ext k; simp
    have c : (#(univ.image fun j => (y j).1) : ℝ) ≤ n := by exact_mod_cast card_image_le.trans (by simp)
    rw [sum_const, nsmul_eq_mul]
    simp only [e, card_product, card_univ, Fintype.card_prod, Nat.cast_mul]
    rw [mul_inv, mul_assoc, mul_comm (Fintype.card P : ℝ)⁻¹, ← mul_assoc (Fintype.card Q : ℝ), mul_inv_cancel₀ hQ.ne', one_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right c (by positivity)
  replay i := by
    rw [Fintype.sum_unique, sub_zero]
    refine (sum_unif (U := P × Q) n).ge.trans (sum_le_sum fun y _ => le_of_eq ?_)
    rw [one_mul, ← prod_erase_mul univ _ (mem_univ i)]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_filter, mem_univ, true_and]
    rw [if_pos (mem_image.2 ⟨i, mem_univ _, rfl⟩)]
  priv := by simp

/-- Without privacy one bit is enough for any n: only the owner's spend is marked, there is no burn and no replay, and δ = 1. -/
noncomputable def marked_worlds (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : Worlds Unit Bool Bool Unit n ε 0 1 where
  μ _ := 1
  ν _ _ := 1
  κ _ _ _ u := if u = false then 1 else 0
  κ' _ i j _ u := if u = decide (j = i) then 1 else 0
  tx _ _ _ _ u := if u = true then 1 else 0
  St _ y := decide (∃ j, y j = true)
  Rej _ σ _ := σ = true
  μ0 := by simp
  μ1 := by simp
  ν0 := by simp
  κ0 _ _ _ _ := by split <;> simp
  κ1 := by simp
  κc _ _ _ _ _ := rfl
  κ'1 := by simp
  κ'c _ _ _ _ _ _ := rfl
  tx0 _ _ _ _ _ := by split <;> simp
  tx1 := by simp
  txc _ _ _ _ _ _ := rfl
  before _ i j h := by funext y u; simp [h.ne]
  slot := by simp
  burn := by
    rw [Fintype.sum_unique]
    refine (sum_eq_zero fun y _ => ?_).le.trans hε
    by_cases h : ∃ j, y j = true
    · obtain ⟨j, hj⟩ := h
      rw [prod_eq_zero (mem_univ j) (by simp [hj])]; simp
    · simp [h]
  replay i := by
    rw [Fintype.sum_unique, sub_zero]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun y _ => ?_) (mem_univ fun j => decide (j = i)))
    · simp
    · exact mul_nonneg (mul_nonneg zero_le_one (prod_nonneg fun _ _ => by split <;> simp))
        (sum_nonneg fun _ _ => by split <;> simp)
  priv i f hf := by
    have pt : ∀ z : Fin n → Bool, ∑ y : Fin n → Bool, 1 * (∏ j, if y j = z j then (1:ℝ) else 0) * f () y = f () z := fun z => by
      rw [sum_eq_single z (fun y _ h => ?_) (by simp)]
      · simp
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
        rw [prod_eq_zero (mem_univ j) (by simp [hj])]; simp
    simp only [Fintype.sum_unique]
    rw [pt fun _ => false, pt fun j => decide (j = i), abs_le]
    have a := hf () fun _ => false
    have b := hf () fun j => decide (j = i)
    constructor <;> linarith

/-- So the exact bound fails once δ is free. -/
theorem privacy_needed : ¬ ∀ (n : ℕ) (δ : ℝ), Worlds Unit Bool Bool Unit n (1/2) 0 δ → n * log (1 / (1/2)) ≤ log (Fintype.card Bool) := fun h => by
  have := h 2 1 (marked_worlds 2 (by norm_num))
  have l : 0 < log 2 := log_pos one_lt_two
  norm_num at this; linarith

end WitnessUpkeep.RetainedStateBound
#print axioms WitnessUpkeep.RetainedStateBound.privacy_needed
#print axioms WitnessUpkeep.RetainedStateBound.prefix_worlds
#print axioms WitnessUpkeep.RetainedStateBound.marked_worlds
