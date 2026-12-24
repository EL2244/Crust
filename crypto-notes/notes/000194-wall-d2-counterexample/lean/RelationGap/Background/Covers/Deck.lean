import RelationGap.Definitions.Topology
import RelationGap.Background.Covers.Lifting

/-!
# The deck group of a universal cover

Over a connected and locally path-connected space, the deck group acts freely and transitively on each fibre, and it is the
fundamental group.
-/

namespace RelationGap.UniversalCover

variable {X : Type} [TopologicalSpace X] (U : UniversalCover X)

/-- A deck transformation, as a continuous map. -/
def deckMap (g : U.deck) : C(U, U) := g.1

theorem proj_deckMap (g : U.deck) (e : U) : U.proj (U.deckMap g e) = U.proj e := g.2 e

/-- A deck transformation is determined by its value at one point. -/
theorem deck_free {g h : U.deck} {e : U} (he : U.deckMap g e = U.deckMap h e) : g = h :=
  Subtype.ext <| DFunLike.coe_injective <|
    U.isCoveringMap.eq_of_comp_eq g.1.continuous h.1.continuous (funext fun e => (g.2 e).trans (h.2 e).symm) e he

variable [LocallyPathConnectedSpace X]

instance : LocallyPathConnectedSpace U := by
  choose chart mem _ using U.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace X U := ⟨.univ, chart, mem, fun _ => trivial⟩
  exact ChartedSpace.locallyPathConnectedSpace X U

/-- To take one point of a fibre to another, lift the projection itself. The lift that goes the other way is its inverse. -/
theorem deck_transitive {e e' : U} (h : U.proj e' = U.proj e) : ∃ g, U.deckMap g e = e' := by
  obtain ⟨f, hf, rfl⟩ := U.isCoveringMap.exists_lift U.proj e e' h
  obtain ⟨g, hg, back⟩ := U.isCoveringMap.exists_lift U.proj (f e) e h.symm
  have inverse {f g : C(U, U)} (hf : U.proj.comp f = U.proj) (hg : U.proj.comp g = U.proj) {e : U} (h : g (f e) = e) :
      Function.LeftInverse g f :=
    DFunLike.congr_fun <| U.isCoveringMap.lift_unique (g := g.comp f) (g' := .id U)
      (by rw [← ContinuousMap.comp_assoc, hg, hf, ContinuousMap.comp_id]) e h
  exact ⟨⟨⟨⟨f, g, inverse hf hg back, inverse hg hf (congrArg f back)⟩, f.continuous, g.continuous⟩,
    DFunLike.congr_fun hf⟩, rfl⟩

/-- The space is the quotient of its universal cover by the deck group, which is therefore its fundamental group. -/
theorem hasFundamentalGroup_deck [PathConnectedSpace X] : HasFundamentalGroup X U.deck := by
  let _ : MulAction U.deck U := { smul g := U.deckMap g, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have quotient : IsQuotientCoveringMap U.proj U.deck := (isQuotientCoveringMap_iff_isCoveringMap_and ..).2
    ⟨U.isCoveringMap, U.isCoveringMap.surjective, ⟨fun g => g.1.continuous⟩, ⟨fun _ _ _ => U.deck_free⟩,
      U.deck_transitive, by rintro ⟨g, rfl⟩; exact U.proj_deckMap g _⟩
  have e : U := Classical.arbitrary U
  exact ⟨‹_›, U.proj e, ⟨(quotient.fundamentalGroupEquiv ⟨e, rfl⟩).trans (MulEquiv.inv' _).symm⟩⟩

end RelationGap.UniversalCover
