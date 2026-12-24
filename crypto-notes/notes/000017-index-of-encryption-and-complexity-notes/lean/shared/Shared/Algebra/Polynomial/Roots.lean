import Mathlib

/-! A nonzero polynomial has at most as many roots as its degree, in the forms that counting arguments use. -/

namespace Polynomial

open Finset

variable {R ι : Type*} [CommRing R] [IsDomain R] {p q : R[X]} {a : R}

theorem card_le_natDegree_of_eval_eq_zero (hp : p ≠ 0) {Z : Finset R} (h : ∀ a ∈ Z, p.eval a = 0) : #Z ≤ p.natDegree :=
  card_le_degree_of_subset_roots fun a ha => (mem_roots hp).2 (h a ha)

theorem card_filter_eval_eq_zero_le [DecidableEq R] (hp : p ≠ 0) (s : Finset R) :
    #{a ∈ s | p.eval a = 0} ≤ p.natDegree :=
  card_le_natDegree_of_eval_eq_zero hp fun _ ha => (mem_filter.1 ha).2

/-- A nonzero polynomial vanishes on at most `deg p` of a family of distinct points. -/
theorem card_filter_eval_comp_eq_zero_le [DecidableEq R] (hp : p ≠ 0) {s : Finset ι} {v : ι → R} (hv : Set.InjOn v s) :
    #{i ∈ s | p.eval (v i) = 0} ≤ p.natDegree := by
  rw [← card_image_of_injOn (hv.mono (coe_subset.2 (filter_subset _ _)))]
  exact card_le_natDegree_of_eval_eq_zero hp (forall_mem_image.2 fun _ hi => (mem_filter.1 hi).2)

/-- Two different polynomials of degree at most `d` agree on at most `d` points. -/
theorem card_filter_eval_eq_eval_le [DecidableEq R] {d : ℕ} (h : p ≠ q) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (s : Finset R) : #{a ∈ s | p.eval a = q.eval a} ≤ d :=
  (card_le_natDegree_of_eval_eq_zero (sub_ne_zero.2 h) fun a ha => by rw [eval_sub, (mem_filter.1 ha).2, sub_self]).trans
    ((natDegree_sub_le p q).trans (max_le hp hq))

theorem sum_rootMultiplicity_le_natDegree (p : R[X]) (s : Finset R) : ∑ a ∈ s, rootMultiplicity a p ≤ p.natDegree := by
  classical
  simp only [← count_roots]
  exact (sum_le_sum_of_subset (subset_union_left (s₂ := p.roots.toFinset))).trans
    ((Multiset.sum_count_eq_card fun a ha => mem_union_right _ (Multiset.mem_toFinset.2 ha)).trans_le (card_roots' p))

/-- A polynomial that shares no root with its derivative has no repeated root. -/
theorem nodup_roots_of_derivative (h : ∀ a, p.IsRoot a → ¬(derivative p).IsRoot a) : p.roots.Nodup := by
  classical
  refine Multiset.nodup_iff_count_le_one.2 fun a => not_lt.1 fun k => ?_
  rw [count_roots] at k
  have := (one_lt_rootMultiplicity_iff_isRoot (rootMultiplicity_pos'.1 (Nat.zero_lt_of_lt k)).1).1 k
  exact h a this.1 this.2

/-- A polynomial that vanishes on a set is a multiple of the product of `X - a` over that set. -/
theorem prod_X_sub_C_dvd_of_eval_eq_zero {s : Finset R} (h : ∀ a ∈ s, p.eval a = 0) : ∏ a ∈ s, (X - C a) ∣ p := by
  by_cases hp : p = 0
  · rw [hp]; exact dvd_zero _
  · exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hp s.val).2
      ((Multiset.le_iff_subset s.nodup).2 fun a ha => (mem_roots hp).2 (h a ha))

/-- The roots of a polynomial that splits, as a tuple. -/
theorem Splits.exists_eq_prod_fin (h : p.Splits) {n : ℕ} (hn : p.natDegree = n) :
    ∃ r : Fin n → R, p = Polynomial.C p.leadingCoeff * ∏ i, (Polynomial.X - Polynomial.C (r i)) := by
  obtain rfl : p.roots.toList.length = n := by rw [Multiset.length_toList, ← h.natDegree_eq_card_roots, hn]
  refine ⟨fun i => p.roots.toList[i.1], ?_⟩
  rw [Fin.prod_univ_fun_getElem p.roots.toList fun a => Polynomial.X - Polynomial.C a, Multiset.prod_map_toList]
  exact h.eq_prod_roots

end Polynomial
