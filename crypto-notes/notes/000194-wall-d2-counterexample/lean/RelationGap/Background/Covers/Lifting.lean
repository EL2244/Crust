import Mathlib

/-!
# Lifting to a covering space

Mathlib's lifting theorems, restated for composites of continuous maps, and the pullback of a cover.
-/

open Set

namespace RelationGap

variable {E X K : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace K] {p : C(E, X)}

theorem isCoveringMap_id : IsCoveringMap (ContinuousMap.id X) := fun _ =>
  IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, univ, trivial, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit.{0, 0} _).symm, fun _ => rfl⟩

theorem _root_.IsCoveringMap.lift_unique [PreconnectedSpace K] (hp : IsCoveringMap p) {g g' : C(K, E)}
    (h : p.comp g = p.comp g') (k : K) (hk : g k = g' k) : g = g' :=
  DFunLike.coe_injective (hp.eq_of_comp_eq g.continuous g'.continuous (congrArg DFunLike.coe h) k hk)

theorem _root_.IsCoveringMap.exists_lift [SimplyConnectedSpace K] [LocallyPathConnectedSpace K] (hp : IsCoveringMap p)
    (f : C(K, X)) (k : K) (e : E) (h : p e = f k) : ∃ g : C(K, E), p.comp g = f ∧ g k = e :=
  (hp.existsUnique_continuousMap_lifts f k e h).exists.imp fun _ h => ⟨DFunLike.coe_injective h.2, h.1⟩

theorem _root_.IsCoveringMap.surjective [PathConnectedSpace X] [Nonempty E] (hp : IsCoveringMap p) :
    Function.Surjective p := fun x =>
  have e : E := Classical.arbitrary E
  ⟨_, (hp.monodromy (.mk (PathConnectedSpace.somePath (p e) x)) ⟨e, rfl⟩).2⟩

/-- A cover can be pulled back along any map. -/
theorem _root_.IsCoveringMap.exists_pullback (hp : IsCoveringMap p) (f : C(K, X)) :
    ∃ (E' : Type) (_ : TopologicalSpace E') (p' : C(E', K)) (f' : C(E', E)),
      IsCoveringMap p' ∧ p.comp f' = f.comp p' ∧ ∀ k e, p e = f k → ∃ e', p' e' = k ∧ f' e' = e := by
  refine ⟨{q : K × E // p q.2 = f q.1}, inferInstance, ⟨(·.1.1), continuous_subtype_val.fst⟩,
    ⟨(·.1.2), continuous_subtype_val.snd⟩, fun k => ?_, ContinuousMap.ext (·.2), fun k e h => ⟨⟨(k, e), h⟩, rfl, rfl⟩⟩
  obtain ⟨discrete, U, hk, hU, -, h, hh⟩ := hp (f k)
  have := h.continuous
  have := h.symm.continuous
  have hV := hU.preimage f.continuous
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage ⟨discrete, f ⁻¹' U, hk, hV, hV.preimage (map_continuous _),
    { toFun q := (⟨q.1.1.1, q.2⟩, (h ⟨q.1.1.2, show p _ ∈ U from q.1.2 ▸ q.2⟩).2)
      invFun q := ⟨⟨(q.1, h.symm (⟨f q.1, q.1.2⟩, q.2)), by rw [← hh, h.apply_symm_apply]⟩, q.1.2⟩
      left_inv q := ?_
      right_inv q := Prod.ext rfl (congrArg Prod.snd (h.apply_symm_apply (⟨f q.1, q.1.2⟩, q.2)) :) }, fun _ => rfl⟩
  let e : p ⁻¹' U := ⟨q.1.1.2, show p _ ∈ U from q.1.2 ▸ q.2⟩
  have he : (⟨f q.1.1.1, q.2⟩, (h e).2) = h e := Prod.ext (Subtype.ext ((hh e).trans q.1.2).symm) rfl
  refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
  exact congrArg Subtype.val ((congrArg h.symm he).trans (h.symm_apply_apply e))

end RelationGap
