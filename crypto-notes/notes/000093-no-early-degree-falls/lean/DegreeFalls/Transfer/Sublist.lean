import DegreeFalls.Regularity.BaseChange
import DegreeFalls.Regularity.Hilbert
import DegreeFalls.Transfer.RandomVector

/-!
# Discarding the spare forms

An independent binary list in the span of a regular list is regular: complete it to a list with that span, which is
regular by (Rank), and drop the added forms by (Concatenation).
-/

namespace DegreeFalls
noncomputable section
open Finset Λ Module Submodule

variable {K V G ι ι' κ ν : Type} [Field K] [Fintype ι] [Fintype ι']

/-- An independent list in the span of `g` is part of a list, no longer than `g`, that spans as much as `g`. -/
private theorem exists_completion {E : Type} [AddCommGroup E] [Module K E] {f : ι → E} {g : ι' → E}
    (hf : LinearIndependent K f) (mem : ∀ i, f i ∈ span K (Set.range g)) :
    ∃ (h : ι' → E) (φ : ι → ι'), Function.Injective φ ∧ (∀ i, h (φ i) = f i) ∧ ∀ i, g i ∈ span K (Set.range h) := by
  classical
  obtain ⟨B, -, sub, spans, independent⟩ := exists_linearIndepOn_extension (K := K) (v := Sum.elim f g)
    ((linearIndepOn_range_iff Sum.inl_injective _).2 hf) (Set.subset_univ _)
  have : FiniteDimensional K (span K (Set.range g)) := .span_of_finite _ (Set.finite_range g)
  obtain ⟨ψ⟩ : Nonempty (B ↪ ι') := by
    refine Function.Embedding.nonempty_of_card_le ((finrank_span_eq_card independent).ge.trans
      ((finrank_mono (span_le.2 ?_)).trans (finrank_range_le_card (R := K) g)))
    rintro _ ⟨⟨i | i, -⟩, rfl⟩
    exacts [mem i, subset_span ⟨i, rfl⟩]
  refine ⟨Function.extend ψ (fun p => Sum.elim f g p) 0, fun i => ψ ⟨.inl i, sub ⟨i, rfl⟩⟩,
    fun i j e => by simpa using e, fun i => ψ.injective.extend_apply _ _ _, fun i => ?_⟩
  refine span_mono ?_ (spans ⟨.inr i, trivial, rfl⟩)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨ψ ⟨p, hp⟩, ψ.injective.extend_apply _ _ _⟩

variable [CharP K 2] [Algebra 𝔽₂ K] [Fintype V] [Fintype κ] [Fintype ν]
  [AddCommMonoid G] [PartialOrder G] [CanonicallyOrderedAdd G] [DecidableEq G]
  {w : V → G} {e : G} {T : Set G} {Δ : Set (Finset V)} {f : ι → ν → 𝔽₂} {g : ι' → ν → K}

/-- An independent binary list in the span of a regular list is regular. The lists consist of vectors of coefficients,
and each vector gives one form in each family `b c` of terms. -/
theorem LiesIn.regular (lies : LiesIn f g) {b : κ → ν → Λ 𝔽₂ V} (hb : ∀ c j, b c j ∈ forms 𝔽₂ w e) (he : e ≠ 0)
    (hT : IsLowerSet T) (hΔ : IsLowerSet Δ)
    (reg : Regular w (fun _ => e) T (outside K Δ) (fun p : κ × ι' => ∑ j, g p.2 j • extend K (b p.1 j)) univ) :
    Regular w (fun _ => e) T (outside 𝔽₂ Δ) (fun p : κ × ι => ∑ j, f p.2 j • b p.1 j) univ := by
  have independent : LinearIndependent K fun i => ofBinary K (f i) := linearIndependent_algebraMap_comp_iff.2 lies.1
  obtain ⟨h, φ, injective, part, spans⟩ := exists_completion independent lies.2
  obtain ⟨form, hform⟩ : ∃ form : κ → (ν → K) →ₗ[K] Λ K V, ∀ c x, ∑ j, x j • extend K (b c j) = form c x :=
    ⟨fun c => Fintype.linearCombination K fun j => extend K (b c j), by simp [Fintype.linearCombination_apply]⟩
  have graded (g : ι' → ν → K) : Graded w (fun _ => e) (outside K Δ) fun p : κ × ι' => form p.1 (g p.2) := by
    refine ⟨isHomogeneous_outside w Δ, fun p => ?_, fun _ => he⟩
    rw [← hform]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (extend_mem_supported (hb p.1 j))
  simp only [hform] at reg
  have completed : Regular w (fun _ => e) T (outside K Δ) (fun p : κ × ι' => form p.1 (h p.2)) univ := by
    refine reg.of_mem_idealOf (graded g) hT (graded h).form fun p _ => Ideal.mem_sup_right ?_
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun K).1 (spans p.2)
    rw [← ha, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(p.1, i), by simp⟩)
  have sublist := completed.comp (graded h) hT (fun p : κ × ι => (p.1, φ p.2)) (S' := univ) (by simp)
    fun _ _ _ _ eq => Function.injective_id.prodMap injective eq
  rw [← regular_extend_iff (K := K) hΔ]
  simpa only [part, ← hform, ofBinary, map_sum, extend_smul] using sublist

end
end DegreeFalls
