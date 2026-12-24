import Foundations.Math.Counting

/-! # Subspaces contained in the span of few vectors

Rules for bounding the dimension of sums, images and products of subspaces from above, in a form where the
bound also records finiteness. -/

noncomputable section

namespace Pke

open Finset Module Submodule

variable {k M M' A ι : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']

/-- `V` is contained in the span of some set of at most `n` vectors. -/
def SpanLE (n : ℕ) (V : Submodule k M) : Prop := ∃ S : Finset M, #S ≤ n ∧ V ≤ span k ↑S

namespace SpanLE

variable {n n' : ℕ} {V V' : Submodule k M}

theorem mono (h : SpanLE n V) (hn : n ≤ n') (hV : V' ≤ V) : SpanLE n' V' :=
  let ⟨S, hS, hVS⟩ := h
  ⟨S, hS.trans hn, hV.trans hVS⟩

theorem finite (h : SpanLE n V) : Module.Finite k V :=
  let ⟨_, _, hVS⟩ := h
  finiteDimensional_of_le hVS

theorem finrank_le (h : SpanLE n V) : finrank k V ≤ n :=
  let ⟨S, hS, hVS⟩ := h
  (finrank_mono hVS).trans ((finrank_span_finset_le_card S).trans hS)

theorem of_finrank_le [Module.Finite k V] (h : finrank k V ≤ n) : SpanLE n V := by
  classical
  refine ⟨univ.image fun i => (finBasis k V i : M), card_image_le.trans (by simpa using h), fun v hv => ?_⟩
  have hsum := congrArg Subtype.val ((finBasis k V).sum_repr ⟨v, hv⟩)
  rw [Submodule.coe_sum] at hsum
  rw [show v = _ from hsum.symm]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span (by simp))

/-- There is a family of exactly `n` vectors of which every element of `V` is a linear combination. -/
theorem exists_spanning (h : SpanLE n V) : ∃ u : Fin n → M, ∀ v ∈ V, ∃ c : Fin n → k, v = ∑ i, c i • u i := by
  obtain ⟨S, hS, hVS⟩ := h
  obtain ⟨en, -, hen⟩ := exists_enum_option S hS
  have hu : ↑S ⊆ Set.range fun i => (en i).getD 0 := fun v hv => (hen v hv).imp fun i hi => by simp [hi]
  refine ⟨fun i => (en i).getD 0, fun v hv => ?_⟩
  simpa only [eq_comm] using (mem_span_range_iff_exists_fun k).1 (span_mono hu (hVS hv))

theorem span_singleton (v : M) : SpanLE 1 (span k {v}) := ⟨{v}, by simp, by simp⟩

theorem map (h : SpanLE n V) (e : M →ₗ[k] M') : SpanLE n (V.map e) := by
  classical
  obtain ⟨S, hS, hVS⟩ := h
  exact ⟨S.image e, card_image_le.trans hS, by simpa [← map_span] using map_mono hVS⟩

theorem iSup [Fintype ι] {V : ι → Submodule k M} (h : ∀ i, SpanLE n (V i)) :
    SpanLE (Fintype.card ι * n) (⨆ i, V i) := by
  classical
  choose S hS hVS using h
  refine ⟨univ.biUnion S, card_biUnion_le_card_mul _ _ _ fun i _ => hS i, iSup_le fun i => (hVS i).trans ?_⟩
  exact span_mono (coe_subset.2 (subset_biUnion_of_mem S (mem_univ i)))

variable [CommRing A] [Algebra k A]

open Pointwise in
theorem mul {V V' : Submodule k A} (h : SpanLE n V) (h' : SpanLE n' V') : SpanLE (n * n') (V * V') := by
  classical
  obtain ⟨S, hS, hVS⟩ := h
  obtain ⟨S', hS', hVS'⟩ := h'
  refine ⟨S * S', card_mul_le.trans (Nat.mul_le_mul hS hS'), ?_⟩
  rw [Finset.coe_mul, ← span_mul_span]
  exact mul_le_mul' hVS hVS'

theorem prod (T : Finset ι) {n : ι → ℕ} {V : ι → Submodule k A} (h : ∀ i ∈ T, SpanLE (n i) (V i)) :
    SpanLE (∏ i ∈ T, n i) (∏ i ∈ T, V i) := by
  induction T using cons_induction with
  | empty => simpa [one_eq_span] using span_singleton (k := k) (1 : A)
  | cons a T ha ih =>
    rw [prod_cons, prod_cons]
    exact (h a (mem_cons_self a T)).mul (ih fun i hi => h i (mem_cons_of_mem hi))

end SpanLE

/-- If each factor belongs to a subspace, the product belongs to the product of these subspaces. -/
theorem prod_mem_prod_submodule [CommRing A] [Algebra k A] (T : Finset ι) {V : ι → Submodule k A} {f : ι → A}
    (h : ∀ i ∈ T, f i ∈ V i) : ∏ i ∈ T, f i ∈ ∏ i ∈ T, V i := by
  induction T using cons_induction with
  | empty => exact one_le.1 le_rfl
  | cons a T ha ih =>
    rw [prod_cons, prod_cons]
    exact mul_mem_mul (h a (mem_cons_self a T)) (ih fun i hi => h i (mem_cons_of_mem hi))

end Pke
