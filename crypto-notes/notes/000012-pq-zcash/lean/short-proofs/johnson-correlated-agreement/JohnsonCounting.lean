import Mathlib
open Finset
set_option linter.unusedSectionVars false
namespace LeafProofGame

/-- Johnson / Corrádi bound: L sets of size ≥ A in a universe of size n with pairwise
intersections ≤ D satisfy L (A² - n D) ≤ n (A - D). -/
theorem johnson {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [Nonempty Λ]
    (S : Λ → Finset ι) (A D : ℕ) (hA : ∀ l, A ≤ #(S l))
    (hD : ∀ l l', l ≠ l' → #(S l ∩ S l') ≤ D) :
    (Fintype.card Λ : ℤ) * (A ^ 2 - Fintype.card ι * D) ≤ Fintype.card ι * (A - D) := by
  classical
  choose T hT hTc using fun l => exists_subset_card_eq (hA l)
  let d : ι → ℤ := fun x => ∑ l, if x ∈ T l then 1 else 0
  have h1 : ∑ x, d x = Fintype.card Λ * A := by
    simp only [d]
    rw [sum_comm]
    simp [hTc]
  have h2 : ∑ x, d x ^ 2 = ∑ l, ∑ l', (#(T l ∩ T l') : ℤ) := by
    simp_rw [d, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l' _ => ?_
    have : ∀ x, (if x ∈ T l then (1 : ℤ) else 0) * (if x ∈ T l' then 1 else 0)
        = if x ∈ T l ∩ T l' then 1 else 0 := by
      intro x; by_cases a : x ∈ T l <;> by_cases b : x ∈ T l' <;> simp [a, b]
    simp_rw [this]
    rw [sum_ite_mem, univ_inter]; simp
  have h3 : ∑ l, ∑ l', (#(T l ∩ T l') : ℤ)
      ≤ Fintype.card Λ * ((A - D) + Fintype.card Λ * D) := by
    calc _ ≤ ∑ l : Λ, ∑ l' : Λ, ((if l = l' then (A - D : ℤ) else 0) + D) := by
          refine sum_le_sum fun l _ => sum_le_sum fun l' _ => ?_
          by_cases h : l = l'
          · subst h; simp [hTc]
          · simp only [h, if_false, zero_add]
            exact_mod_cast (card_le_card (inter_subset_inter (hT l) (hT l'))).trans (hD l l' h)
      _ = _ := by simp [sum_add_distrib]
  have h4 := sq_sum_le_card_mul_sum_sq (s := univ) (f := d)
  rw [h1, h2, card_univ] at h4
  have hL : (0 : ℤ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have h5 := h4.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ hL
  linarith

open Classical in
/-- Σ over nonzero r of |{u ∈ U∖0 : u ∈ rV}| ≤ |U∖0|·|V∖0| for any subsets of a field.
This and the next theorem are the pair count in the wallet proof's completeness lemma (Lemma 6 of blake3-leaf-proof). -/
theorem inter_dilate_sum {F : Type*} [Field F] [Fintype F] (U V : Finset F) :
    ∑ r : F, #{u ∈ U.erase 0 | ∃ v ∈ V, u = r * v} ≤ #(U.erase 0) * #(V.erase 0) := by
  simp_rw [card_filter]
  rw [sum_comm, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro u hu
  have hu0 : u ≠ 0 := ne_of_mem_erase hu
  rw [← card_filter]
  apply card_le_card_of_injOn (fun r => u / r)
  · intro r hr
    simp only [coe_filter, mem_univ, true_and] at hr
    obtain ⟨v, hv, e⟩ := hr
    have hr0 : r ≠ 0 := by rintro rfl; exact hu0 (by simpa using e)
    have hv0 : v ≠ 0 := by rintro rfl; exact hu0 (by simpa using e)
    have : u / r = v := by rw [e]; field_simp
    simp [this, hv, hv0]
  · intro r _ r' _ e
    simp only [div_eq_mul_inv] at e
    exact inv_injective (mul_left_cancel₀ hu0 e)

open Classical in
/-- Markov form: the r for which U∖0 meets rV in at least c points. -/
theorem inter_dilate_tail {F : Type*} [Field F] [Fintype F] (U V : Finset F) (c : ℕ) :
    #{r : F | c ≤ #{u ∈ U.erase 0 | ∃ v ∈ V, u = r * v}} * c ≤ #(U.erase 0) * #(V.erase 0) := by
  refine le_trans ?_ (inter_dilate_sum U V)
  rw [← smul_eq_mul]
  refine le_trans (card_nsmul_le_sum _ _ _ fun r hr => (mem_filter.mp hr).2) ?_
  exact sum_le_sum_of_subset (filter_subset _ _)

#print axioms johnson
#print axioms inter_dilate_sum
#print axioms inter_dilate_tail
end LeafProofGame
