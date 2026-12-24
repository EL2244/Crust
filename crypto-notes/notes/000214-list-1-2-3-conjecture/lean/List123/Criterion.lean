import List123.Nullstellensatz
import List123.Statements
import List123.Refined
import Shared.LinearAlgebra.Determinant

/-!
# The counting criterion

This is Section 4.2: write every row once more than it is needed. The determinant of the refined splitting theorem takes at
most one copy of each row, so the copies that are needed survive, and only Hall's condition remains to be checked.
-/

open Finset MvPolynomial

namespace List123

variable {K ι σ : Type*} [Field K] [Fintype σ]

/-! ## Saving the extra copy of one form -/

/-- The number of spare values of a set of forms is submodular. -/
theorem sum_occurring_submodular [DecidableEq ι] (A : Matrix ι σ K) (c : σ → ℕ) (J J' : Finset ι) :
    ∑ i ∈ occurring A (J ∪ J'), c i + ∑ i ∈ occurring A (J ∩ J'), c i ≤
      ∑ i ∈ occurring A J, c i + ∑ i ∈ occurring A J', c i := by
  classical
  rw [← sum_union_inter (s₁ := occurring A J)]
  refine add_le_add (sum_le_sum_of_subset fun i => ?_) (sum_le_sum_of_subset fun i => ?_) <;>
    simp only [mem_union, mem_inter, mem_occurring] <;> grind

/-- If a submodular surplus is never below `-1`, then the sets that fall short have an element in common. -/
theorem exists_mem_of_surplus_neg [Fintype ι] [DecidableEq ι] [Nonempty ι] (h : Finset ι → ℤ) (h_empty : h ∅ = 0)
    (h_ge : ∀ J, -1 ≤ h J) (h_sub : ∀ J J', h (J ∪ J') + h (J ∩ J') ≤ h J + h J') : ∃ j₀, ∀ J, h J < 0 → j₀ ∈ J := by
  by_cases hex : ∃ J, h J < 0
  · -- These sets are closed under intersection, so the smallest of them lies in all the others.
    obtain ⟨J₀, hJ₀, hmin⟩ := exists_min_image ({J | h J < 0} : Finset (Finset ι)) card (hex.imp (by simp))
    simp only [mem_filter, mem_univ, true_and] at hJ₀ hmin
    obtain ⟨j₀, hj₀⟩ : J₀.Nonempty := nonempty_iff_ne_empty.2 (by rintro rfl; omega)
    refine ⟨j₀, fun J hJ => ?_⟩
    have : h (J₀ ∩ J) < 0 := by linarith [h_sub J₀ J, h_ge (J₀ ∪ J)]
    exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (hmin _ this)) hj₀
  · exact ⟨Classical.arbitrary ι, fun J hJ => (hex ⟨J, hJ⟩).elim⟩

/-- **Corollary 4.2(a).** Every form but one gets an extra copy, and that one is kept out of the determinant. -/
theorem hasMonomialDividing_of_count [CharZero K] [Fintype ι] (A : Matrix ι σ K) (t : ι → ℕ) (c : σ → ℕ)
    (ht : ∀ j, 1 ≤ t j) (h : ∀ J : Finset ι, J.Nonempty → ∑ j ∈ J, t j + #J - 1 ≤ ∑ i ∈ occurring A J, c i) :
    HasMonomialDividing (∏ j, rowForm A j ^ t j) c := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ J, ((∑ i ∈ occurring A J, c i : ℕ) - (∑ j ∈ J, t j + #J : ℕ) : ℤ) < 0 → j₀ ∈ J := by
    refine exists_mem_of_surplus_neg _ (by simp [occurring]) (fun J => ?_) fun J J' => ?_
    · obtain rfl | hJ := J.eq_empty_or_nonempty
      · simp [occurring]
      · have := h J hJ
        omega
    · have := sum_occurring_submodular A c J J'
      have := sum_union_inter (s₁ := J) (s₂ := J') (f := t)
      have := card_union_add_card_inter J J'
      omega
  let b j := t j + if j ≠ j₀ then 1 else 0
  have hall (J : Finset ι) : ∑ j ∈ J, b j ≤ ∑ i ∈ occurring A J, c i := by
    rw [sum_add_distrib, ← card_filter, filter_ne']
    by_cases hJ : j₀ ∈ J
    · have := h J ⟨j₀, hJ⟩
      have := card_erase_add_one hJ
      omega
    · have := mt (hj₀ J) hJ
      rw [erase_eq_of_notMem hJ]
      omega
  obtain ⟨k, J, I, hJ, -, hmon⟩ := exists_refined_split A b c (fun j => (ht j).trans (Nat.le_add_right _ _)) hall j₀
  refine hmon.of_dvd (Dvd.dvd.mul_left (prod_dvd_prod_of_dvd _ _ fun j _ => pow_dvd_pow _ ?_) _)
  grind

/-! ## Saving the extra copies of the forms with a single variable -/

/-- A form with a single variable divides that variable. -/
theorem rowForm_dvd_X {A : Matrix ι σ K} {j : ι} {i : σ} (h : #(occurring A {j}) = 1) (hi : A j i ≠ 0) :
    rowForm A j ∣ X i := by
  have hzero (i' : σ) (hne : i' ≠ i) : A j i' = 0 :=
    by_contra fun hi' => hne (card_le_one.1 h.le i' (by simpa) i (by simpa))
  refine Dvd.intro_left (C (A j i)⁻¹) ?_
  rw [rowForm_eq_sum, Fintype.sum_eq_single i fun i' hne => by simp [hzero i' hne], C_mul', inv_smul_smul₀ hi]

/-- **Corollary 4.2(b).** A form with a single variable needs no extra copy: if the determinant takes its row, then it also
takes its column, and so gives back its variable. -/
theorem hasMonomialDividing_of_count_single [CharZero K] [Fintype ι] (A : Matrix ι σ K) (t : ι → ℕ) (c : σ → ℕ)
    (ht : ∀ j, 1 ≤ t j)
    (h : ∀ J : Finset ι, ∑ j ∈ J, (if #(occurring A {j}) = 1 then t j else t j + 1) ≤ ∑ i ∈ occurring A J, c i) :
    HasMonomialDividing (∏ j, rowForm A j ^ t j) c := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨k, J, I, -, hdet, hmon⟩ := exists_refined_split A _ c (fun j => by grind) h (Classical.arbitrary ι)
  obtain ⟨π, hπ⟩ := Matrix.exists_perm_ne_zero_of_det_ne_zero hdet
  have givenBack : ∏ j ∈ univ.map J, (if #(occurring A {j}) = 1 then rowForm A j else 1) ∣ ∏ r, X (I r) := by
    rw [prod_map, ← Equiv.prod_comp π]
    refine prod_dvd_prod_of_dvd _ _ fun r _ => ?_
    split_ifs with hr
    exacts [rowForm_dvd_X hr (hπ r), one_dvd _]
  refine hmon.of_dvd (dvd_trans ?_ (mul_dvd_mul_right givenBack _))
  rw [← Fintype.prod_ite_mem (univ.map J), ← prod_mul_distrib]
  refine prod_dvd_prod_of_dvd _ _ fun j _ => ?_
  split_ifs
  · rw [← pow_succ', Nat.sub_add_cancel (ht j)]
  all_goals exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

/-! ## The criterion -/

theorem general_criterion : GeneralCriterion := fun _ _ _ _ _ _ _ A t c ht h =>
  h.elim (hasMonomialDividing_of_count A t c ht) (hasMonomialDividing_of_count_single A t c ht)

theorem monomial_suffices : MonomialSuffices := fun _ _ _ _ _ _ _ _ _ h => h.exists_avoiding

/-- **Theorem 1.2 (Counting criterion).** -/
theorem canBeMet_of_count [CharZero K] [Fintype ι] (A : Matrix ι σ K) (α : ι → K) (L : σ → Finset K)
    (hL : ∀ i, (L i).Nonempty) (h : ∀ J : Finset ι, J.Nonempty → 2 * #J - 1 ≤ spareValues A L J) : CanBeMet A α L := by
  have hmon := hasMonomialDividing_of_count A (fun _ => 1) (fun i => #(L i) - 1) (fun _ => le_rfl)
    (by simpa [spareValues, two_mul] using h)
  obtain ⟨y, hy, hne⟩ := hmon.exists_avoiding L (fun j => {α j}) (fun i => Nat.sub_lt (hL i).card_pos one_pos) (by simp)
  exact ⟨y, hy, by simpa using hne⟩

theorem counting_criterion : CountingCriterion := fun _ _ _ _ _ _ _ => canBeMet_of_count

end List123
