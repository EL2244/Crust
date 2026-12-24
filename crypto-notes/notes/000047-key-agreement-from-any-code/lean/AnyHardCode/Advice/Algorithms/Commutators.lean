import AnyHardCode.Advice.Algorithms.Solvable

/-! # Commutators of unbounded depth

Each use of the commutator rule turns two labels into their commutator, and the rule is used many times. So we want a set of
labels each of which is a commutator of two others. A finite group that is not solvable has a nontrivial such set.
In a small group the largest one is found by striking out, again and again, what is not a commutator of what is left. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open Subgroup (normalizer)
open scoped commutatorElement

section
variable {G : Type} [Group G] {R T : Subgroup G}

/-- The commutators of the members of a set. -/
private abbrev commutators (D : Set G) : Set G := Set.image2 (⁅·, ·⁆) D D

/-- Among the normal subsets that are closed under commutators and generate a group that is not solvable, a minimal one consists
of its own commutators. -/
private theorem exists_subset_commutators [Finite G] (nonsolvable : ¬Group.IsSolvable T) :
    ∃ D ⊆ (T : Set G), D ⊆ commutators D ∧ ¬Group.IsSolvable (Subgroup.closure D) := by
  let Good (D : Set G) :=
    D ⊆ T ∧ (∀ t ∈ T, ∀ d ∈ D, t * d * t⁻¹ ∈ D) ∧ commutators D ⊆ D ∧ ¬Group.IsSolvable (Subgroup.closure D)
  have whole : Good T := ⟨le_rfl, fun t ht d hd => (T.le_normalizer ht d).1 hd,
    Set.image2_subset_iff.2 (Subgroup.commutator_le.1 T.commutator_le_self), by rwa [T.closure_eq]⟩
  obtain ⟨D, ⟨inside, normal, closed, large⟩, minimal⟩ := exists_minimal_of_wellFoundedLT Good ⟨T, whole⟩
  have normal' : ∀ t ∈ T, ∀ d ∈ commutators D, t * d * t⁻¹ ∈ commutators D := by
    rintro t ht _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, normal t ht a ha, _, normal t ht b hb, (conjugate_commutatorElement ..).symm⟩
  have derived : ⁅Subgroup.closure D, Subgroup.closure D⁆ ≤ Subgroup.closure (commutators D) :=
    commutator_closure_le (((Subgroup.closure_le T).2 inside).trans <|
      Subgroup.le_normalizer_closure_iff.2 fun t ht d hd => Subgroup.subset_closure (normal' t ht d hd))
      fun a ha b hb => Subgroup.subset_closure ⟨a, ha, b, hb, rfl⟩
  exact ⟨D, inside, minimal ⟨closed.trans inside, normal', Set.image2_subset closed closed,
    fun _ => large (isSolvable_of_commutator (isSolvable_of_le derived))⟩ closed, large⟩

/-- Modulo `R`, a commutator depends only on the cosets of its arguments. -/
private theorem commutator_congr (normal : T ≤ normalizer (R : Set G)) (a b a' b' : T) (ha : a.1⁻¹ * a' ∈ R)
    (hb : b.1⁻¹ * b' ∈ R) : ⁅a'.1, b'.1⁆⁻¹ * ⁅a.1, b.1⁆ ∈ R := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer normal
  have same {g g' : T} : QuotientGroup.mk' (R.subgroupOf T) g = QuotientGroup.mk' _ g' ↔ g.1⁻¹ * g' ∈ R := QuotientGroup.eq
  exact (same (g := ⁅a', b'⁆) (g' := ⁅a, b⁆)).1 (by rw [map_commutatorElement, map_commutatorElement, same.2 ha, same.2 hb])

end

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {R T : ∀ a, Subgroup (Perm (V a))}

/-- In a small quotient `T / R` one can find elements that are commutators of one another. If `R` is solvable and `T` is
not, then they are not all trivial. -/
theorem exists_commutators (hR : PTime e R) (hT : PTime e T) (normal : ∀ a, T a ≤ normalizer (R a : Set (Perm (V a))))
    (index : PBound e fun a => (R a).relIndex (T a)) :
    ∃ Λ : ∀ a, Finset (Perm (V a)), PTime e Λ ∧ ∀ a, #(Λ a) ≤ (R a).relIndex (T a) ∧
      (∀ t ∈ Λ a, t ∈ T a ∧ ∃ b ∈ Λ a, ∃ c ∈ Λ a, t⁻¹ * ⁅b, c⁆ ∈ R a) ∧
      (Group.IsSolvable (R a) → ¬Group.IsSolvable (T a) → ∃ t ∈ Λ a, t ∉ R a) := by
  classical
  have points := hT.coeSubgroup.points
  obtain ⟨all, hall, transversal⟩ := hT.exists_transversal (H := R) (by polytime) index
  -- No member of a set that consists of its own commutators is ever struck out.
  let Spares (a) (Λ : Finset (Perm (V a))) := ∀ D ⊆ (T a : Set _), D ⊆ commutators D → ∀ d ∈ D, ∃ t ∈ Λ, t⁻¹ * d ∈ R a
  let strike (a) (Λ : Finset (Perm (V a))) := {t ∈ Λ | ∃ b ∈ Λ, ∃ c ∈ Λ, t⁻¹ * ⁅b, c⁆ ∈ R a}
  have keeps (a Λ) : Λ ⊆ all a ∧ Spares a Λ → strike a Λ ⊆ all a ∧ Spares a (strike a Λ) := by
    refine fun ⟨subset, spares⟩ => ⟨(filter_subset ..).trans subset, fun D inside deep d hd => ?_⟩
    obtain ⟨b', hb', c', hc', rfl⟩ := deep hd
    obtain ⟨t, ht, same⟩ := spares D inside deep _ hd
    obtain ⟨b, hb, first⟩ := spares D inside deep b' hb'
    obtain ⟨c, hc, second⟩ := spares D inside deep c' hc'
    have congruent := commutator_congr (normal a) ⟨b, (transversal a).mem b (subset hb)⟩ ⟨c, (transversal a).mem c (subset hc)⟩
      ⟨b', inside hb'⟩ ⟨c', inside hc'⟩ first second
    exact ⟨t, mem_filter.2 ⟨ht, b, hb, c, hc, by simpa only [mul_assoc, mul_inv_cancel_left] using mul_mem same congruent⟩, same⟩
  have time : PTime (ext e fun a => Finset (Perm (V a))) fun p => strike p.1 p.2 :=
    .finsetFilter .var <| .bex PTime.var.weaken <| .bex PTime.var.weaken.weaken <| by simp only [commutatorElement_def]; polytime
  obtain ⟨Λ, hΛ, stable⟩ := SmallIf.exists_fixedPoint (P := fun a Λ => Λ ⊆ all a ∧ Spares a Λ)
    ((SmallIf.finset_card_le hall.card.pbound (.permutations points)).mono fun _ _ holds => card_le_card holds.1) strike
    (fun _ Λ => #Λ) hall time hall.card.pbound
    (fun a => ⟨Subset.rfl, fun _ inside _ d hd => (transversal a).covers d (inside hd)⟩) keeps
    fun a Λ shrinks => card_lt_card ((filter_subset ..).ssubset_of_ne shrinks)
  refine ⟨Λ, hΛ, fun a => ?_⟩
  obtain ⟨⟨subset, spares⟩, stable⟩ := stable a
  refine ⟨(card_le_card subset).trans (transversal a).card_le,
    fun t ht => ⟨(transversal a).mem t (subset ht), filter_eq_self.1 stable t ht⟩, fun _ nonsolvable => ?_⟩
  obtain ⟨D, inside, deep, large⟩ := exists_subset_commutators nonsolvable
  obtain ⟨d, hd, outside⟩ := Set.not_subset.1 fun trivial => large (isSolvable_of_le ((Subgroup.closure_le (R a)).2 trivial))
  obtain ⟨t, ht, same⟩ := spares D inside deep d hd
  exact ⟨t, ht, fun trivial => outside (by simpa using mul_mem trivial same)⟩

end AnyHardCode.Advice
