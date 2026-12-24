import RelationGap.RelationModule.Relations
import RelationGap.RelationModule.Generators

/-!
# Section 3: the relation module

The fifth relation has a circular proof that homology accepts. Lemma 3.1 is in `RelationModule/Braids.lean`, and Lemma 3.2
in `RelationModule/Relations.lean`.
-/

open scoped commutatorElement

namespace RelationGap

/-- **The implications (2.1).** Given the first four relations, [a², b²] = 1 ⟹ u³ = 1 ⟹ z² = 1 ⟹ a² = 1. -/
theorem FourRelations.circle {Γ : Type} [Group Γ] {a b u v t : Γ} (h : FourRelations a b u v t)
    (twists : ⁅a ^ 2, b ^ 2⁆ = 1) : a ^ 2 = 1 := by
  have hu : u ^ 3 = 1 := by rw [h.u_eq, h.ab.plait, twists]
  have hz : ((u * v) ^ 3) ^ 2 = 1 := h.uv.cube_sq hu
  rwa [← h.conj_a, conj_pow, conj_eq_one_iff] at hz

/-- **R = N[R,R].** The fifth relator is used, but only to see that a² and b² lie in R. -/
theorem fifth_relator_mem (M : Subgroup F) [M.Normal] (hN : ∀ i, firstFour i ∈ M)
    (hRR : ∀ x ∈ R, ∀ y ∈ R, ⁅x, y⁆ ∈ M) : relator 4 ∈ M := by
  have ha : F.a ^ 2 ∈ R := relator_mem_R 4
  have hb : F.b ^ 2 ∈ R := (QuotientGroup.eq_one_iff _).1 <|
    (fourRelations_quotient firstFour_mem_R).ab.pow_eq_one (n := 2) ((QuotientGroup.eq_one_iff _).2 ha)
  exact (QuotientGroup.eq_one_iff _).1 <|
    (fourRelations_quotient hN).circle ((QuotientGroup.eq_one_iff _).2 (hRR _ ha _ hb))

/-- **Proposition 3.3.** The classes of r₁, …, r₄ generate the relation module. -/
theorem four_generate :
    Submodule.span (MonoidAlgebra ℤ G) (Set.range fun i => RelationModule.of ⟨_, firstFour_mem_R i⟩) = ⊤ :=
  RelationModule.span_eq_top _ fun M _ hN hRR => R_le hN (fifth_relator_mem M hN hRR)

/-- **Proposition 3.3.** No three elements generate it. -/
theorem least_module_generators :
    IsLeast {n | ∃ s : Fin n → RelationModule R, Submodule.span (MonoidAlgebra ℤ G) (Set.range s) = ⊤} 4 :=
  ⟨⟨_, four_generate⟩, fun _ ⟨_, hs⟩ => RelationModule.le_card_generators firstFour_mem_R firstFour_independent hs⟩

end RelationGap
