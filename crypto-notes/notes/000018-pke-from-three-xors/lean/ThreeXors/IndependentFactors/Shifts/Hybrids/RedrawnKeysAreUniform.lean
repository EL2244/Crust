import ThreeXors.IndependentFactors.Shifts.Hybrids.HybridsByRank

/-! # Fresh keys are uniform

When the keys of a bundle are drawn afresh, any family of distinct keys from that bundle is uniform (`law_replace`). The
hybrids for single bundles (Lemma 27.13) start from this. -/

noncomputable section

namespace Pke

open Classical

/-- Distinct coordinates of a uniform family are jointly uniform. -/
theorem law_restrict_pi {ι κ : Type} [Finite ι] [Finite κ] {K : ι → Type} [∀ i, Finite (K i)] [∀ i, Nonempty (K i)]
    {e : κ → ι} (h : e.Injective) : (law fun (f : ∀ i, K i) j => f (e j)) = unif (∀ j, K (e j)) :=
  law_fst_of_bijective ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) K).trans (.prodCongr
    (Equiv.piCongrLeft (fun i : Set.range e => K i) (.ofInjective e h)).symm (.refl _))).bijective

namespace IndependentFactors.Shift

/-- After the keys in `A` are drawn afresh, distinct keys in `A` are jointly uniform. -/
theorem law_replace {H : Type} [Finite H] {K : H → Type} [∀ h, Finite (K h)] [∀ h, Nonempty (K h)] (k : ∀ h, K h)
    {A : Set H} {I : Type} [Finite I] {ι : I → H} (inj : ι.Injective) (mem : ∀ i, ι i ∈ A) :
    (law fun a i => replace k A a (ι i)) = unif (∀ i, K (ι i)) := by
  simpa only [replace, mem, dite_true] using law_restrict_pi (K := fun h : A => K h) (e := fun i => ⟨ι i, mem i⟩)
    fun _ _ e => inj (congrArg Subtype.val e)

end IndependentFactors.Shift

end Pke
