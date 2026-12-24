import Mathlib
import Foundations.PolyTime.Search.Solve

/-! For a family of vectors: equations defining its span, its space of linear relations, a basis, and its rank. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
  [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] {v : ∀ a, ι a → κ a → F2}

/-- A computed system of linear equations whose solution set is the span of the given vectors. -/
theorem PTime.exists_equations (hv : PTime e v) (hκ : Listed e κ) : ∃ R : ∀ a, κ a → κ a → F2, PTime e R ∧
    ∀ a (b : κ a → F2), b ∈ Submodule.span F2 (Set.range (v a)) ↔ ∀ l, ∑ k, R a l k * b k = 0 := by
  classical
  have hι := hv.listed
  obtain ⟨M, hM, solve⟩ := hv.exists_solver hκ
  refine ⟨fun a l k => (if l = k then 1 else 0) + ∑ i, M a k i * v a i l, by ptime, fun a b => ?_⟩
  have eq (l) : ∑ k, ((if l = k then 1 else 0) + ∑ i, M a k i * v a i l) * b k =
      b l + (∑ i, (∑ k, b k * M a k i) • v a i) l := by
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_comm (b _), mul_right_comm _ (b _)]
  simp only [eq, CharTwo.add_eq_zero, ← funext_iff]
  exact ⟨solve a b, fun h => (Submodule.mem_span_range_iff_exists_fun F2).2 ⟨_, h.symm⟩⟩

/-- A computed family that spans the space of linear relations among the given vectors. -/
theorem PTime.exists_kernel (hv : PTime e v) (hκ : Listed e κ) : ∃ w : ∀ a, ι a → ι a → F2, PTime e w ∧
    ∀ a (c : ι a → F2), c ∈ Submodule.span F2 (Set.range (w a)) ↔ ∑ i, c i • v a i = 0 := by
  classical
  have hι := hv.listed
  obtain ⟨M, hM, solve⟩ := hv.exists_solver hκ
  refine ⟨fun a j i => (if j = i then 1 else 0) + ∑ k, v a j k * M a k i, by ptime,
    fun a c => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine Submodule.span_le (p := LinearMap.ker (Fintype.linearCombination F2 (v a))).2 ?_ h
    rintro _ ⟨j, rfl⟩
    have := solve a (v a j) (Submodule.subset_span ⟨j, rfl⟩)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply, add_smul, Finset.sum_add_distrib,
      ← this, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact ZModModule.add_self _
  · refine (Submodule.mem_span_range_iff_exists_fun F2).2 ⟨c, funext fun i => ?_⟩
    have zero (k) : ∑ j, c j * v a j k = 0 := by simpa using congrFun h k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, zero, zero_mul, Finset.sum_const_zero, add_zero]

open Classical in
/-- One greedy step: the index `i` joins `s` exactly when `v i` is not in the span of the vectors indexed by `s`. -/
private noncomputable def select {ι V : Type} [AddCommGroup V] [Module F2 V] (v : ι → V) (s : Finset ι) (i : ι) :
    Finset ι := if v i ∈ Submodule.span F2 (v '' s) then s else insert i s

private theorem select_foldl {ι V : Type} [AddCommGroup V] [Module F2 V] (v : ι → V) (l : List ι) :
    LinearIndepOn F2 v (l.foldl (select v) ∅ : Finset ι) ∧
      ∀ i ∈ l, v i ∈ Submodule.span F2 (v '' (l.foldl (select v) ∅ : Finset ι)) := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l j ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton]
    generalize l.foldl (select v) ∅ = s at ih
    unfold select
    split_ifs with h
    · exact ⟨ih.1, fun i hi => hi.elim (ih.2 i) (· ▸ h)⟩
    · rw [Finset.coe_insert]
      refine ⟨ih.1.insert h, fun i hi => hi.elim (fun hi => ?_) fun hi => ?_⟩
      · exact Submodule.span_mono (Set.image_mono (Set.subset_insert ..)) (ih.2 i hi)
      · exact Submodule.subset_span ⟨j, Set.mem_insert .., congrArg v hi.symm⟩

/-- A computed subfamily that is linearly independent and maximal with this property. -/
theorem PTime.exists_basis (hv : PTime e v) : ∃ s : ∀ a, Finset (ι a), PTime e s ∧ ∀ a,
    (∀ c : ι a → F2, ∑ i ∈ s a, c i • v a i = 0 → ∀ i ∈ s a, c i = 0) ∧
      ∀ i, v a i ∈ Submodule.span F2 (v a '' s a) := by
  classical
  have hι := hv.listed
  refine ⟨fun a => (Unif.allOf (ι a)).foldl (select (v a)) ∅, ?_, fun a => ?_⟩
  · refine PTime.foldl (by ptime) hι (by ptime) ?_
    unfold select
    ptime
  · obtain ⟨indep, spans⟩ := select_foldl (v a) (Unif.allOf (ι a))
    exact ⟨linearIndepOn_finset_iff.1 indep, fun i => spans i (mem_allOf i)⟩

/-- A computed subfamily forming a basis of the span of the whole family. -/
theorem PTime.exists_basis_card (hv : PTime e v) : ∃ s : ∀ a, Finset (ι a), PTime e s ∧ ∀ a,
    Submodule.span F2 (v a '' s a) = Submodule.span F2 (Set.range (v a)) ∧
      (s a).card = Module.finrank F2 (Submodule.span F2 (Set.range (v a))) := by
  obtain ⟨s, hs, h⟩ := hv.exists_basis
  refine ⟨s, hs, fun a => ?_⟩
  have eq : Submodule.span F2 (v a '' s a) = Submodule.span F2 (Set.range (v a)) :=
    le_antisymm (Submodule.span_mono (Set.image_subset_range ..))
      (Submodule.span_le.2 (Set.range_subset_iff.2 (h a).2))
  have indep : LinearIndependent F2 fun i : s a => v a i := linearIndepOn_finset_iff.2 (h a).1
  refine ⟨eq, ?_⟩
  rw [← eq, Set.image_eq_range]
  exact (Fintype.card_coe _).symm.trans (finrank_span_eq_card indep).symm

end Pke.Unif
