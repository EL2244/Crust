import HyperbolicNonsofic.Curvature.Contraction
import HyperbolicNonsofic.Curvature.NoTorsion
import HyperbolicNonsofic.Curvature.UniversalCover

/-!
# Section 3.3: what negative curvature gives

Let `Λ` be the fundamental group of a finite complex of triangles whose links have girths at least 8, 6 and 6. Then `Λ`
is hyperbolic and torsion-free, and every 2-cochain defines a central extension in which the coefficients survive.

The paper quotes the Cartan–Hadamard theorem for this. The proof here is combinatorial:

* `UniversalCover` builds the cover on which `Λ` acts;
* `Rewriting` shows that any two of its vertices are joined by a unique straight path;
* `Combing` deduces that every 2-cochain on it is a coboundary;
* `Contraction` deduces that it is hyperbolic;
* `NoTorsion` shows that no element of finite order can act freely on it;
* `SimplicialCover` translates the cover into the terms of `Definitions`.

Here `Λ` is given by its presentation. `Topology` shows that it is the fundamental group of the space, and that the
cover is contractible. The locally CAT(−1) metric is built separately, in `Metric`.
-/

namespace HyperbolicNonsofic.TriangleComplex.Presentation

variable {V Λ : Type} [Group Λ] {Y : TriangleComplex V} {T : SimpleGraph V} (P : Y.Presentation T Λ)

/-- The deck transformations. -/
local instance deck : MulAction Λ (V × Λ) where
  smul l a := (a.1, l * a.2)
  one_smul _ := Prod.ext rfl (one_mul _)
  mul_smul _ _ _ := Prod.ext rfl (mul_assoc ..)

theorem deck_smul (l : Λ) (a : V × Λ) : l • a = (a.1, l * a.2) := rfl

theorem isInvariant_cover : P.cover.IsInvariant Λ where
  type_smul _ _ := rfl
  tri_smul _ _ _ _ := by simp [cover, deck_smul, mul_assoc]

theorem deck_free (l : Λ) (a : V × Λ) (h : l • a = a) : l = 1 := by simpa [deck_smul, Prod.ext_iff] using h

variable [Fintype V] (curved : Y.NegativelyCurved)
include P curved

/-- **The fundamental group is hyperbolic**, because it acts freely and cocompactly on a hyperbolic graph. -/
theorem wordHyperbolic : WordHyperbolic Λ := by
  obtain ⟨o⟩ := P.connected_cover.nonempty
  refine wordHyperbolic_of_action (P.simplyConnected_cover.isHyperbolic (P.negativelyCurved_cover curved))
    (fun l _ _ => Or.imp (P.isInvariant_cover.arc_smul l) (P.isInvariant_cover.arc_smul l)) o ?locallyFinite ?proper
    ?cocompact
  case locallyFinite =>
    exact fun _ => .of_finite_image (f := Prod.fst) (Set.toFinite _) fun _ hb _ hc => P.eq_of_adj hb hc
  case proper => exact (Set.finite_singleton 1).subset fun l => deck_free l o
  case cocompact =>
    exact ⟨Set.range (·, 1), Set.finite_range _, fun (v, l) => ⟨l, _, ⟨v, rfl⟩, by simp [deck_smul]⟩⟩

/-- **The fundamental group is torsion-free.** -/
theorem torsionFree : TorsionFree Λ :=
  P.simplyConnected_cover.torsionFree (P.negativelyCurved_cover curved).nonpositive P.isInvariant_cover deck_free

/-- **Any 2-cochain `φ` can be realized**: in some group that contains the coefficients `A` in its centre, there are
labels on the edges that are trivial on the tree and multiply to `φ` around each triangle. As in the proof of
Proposition 4.2, they come from a 1-cochain on the universal cover whose coboundary is `φ`. -/
theorem exists_central_extension {A : Type} [CommGroup A] (φ : V → V → V → A) (cyclic : ∀ u v w, φ v w u = φ u v w) :
    ∃ (Γ : Type) (_ : Group Γ) (ι : A →* Γ) (c : V → V → Γ), Function.Injective ι ∧ (∀ a g, ι a * g = g * ι a) ∧
      Y.TrivialOn T c ∧ ∀ ⦃u v w⦄, Y.Tri u v w → c u v * c v w * c w u = ι (φ u v w) := by
  obtain ⟨β, hβ⟩ := P.simplyConnected_cover.exists_primitive (P.negativelyCurved_cover curved).nonpositive
    (fun a b c => φ a.1 b.1 c.1) fun _ _ _ => cyclic ..
  obtain ⟨t, trivial⟩ := P.exists_gauge β
  refine ⟨A ≀ᵣ Λ, inferInstance, constantLabel, _, fun _ _ h => congrArg (·.left 1) h, fun a g => ?_, trivial,
    fun _ _ _ => P.descend_around fun a b c h => ?_⟩
  · ext <;> simp [constantLabel, mul_comm]
  · calc _ = t a * (β a b * β b c * β c a) * (t a)⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = _ := by rw [mul_inv_cancel_comm, hβ h]

end HyperbolicNonsofic.TriangleComplex.Presentation
