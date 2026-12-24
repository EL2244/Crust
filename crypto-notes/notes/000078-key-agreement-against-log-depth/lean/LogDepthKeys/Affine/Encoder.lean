import LogDepthKeys.Affine.Replacement
import Shared.Probability.Basic

/-!
# Putting the coins back

A private replacement by labels is given by a linear map from the sender's input and two coins for each new label to the
new pairs. With uniform coins, that map is private in the paper's sense (Definition 11.1).
-/

noncomputable section

namespace LogDepthKeys

open Complexity

variable {Y ι κ α β : Type} [AddCommGroup α] [Module F2 α] [AddCommGroup β] [Module F2 β] {φ : κ → Y → F2}

/-- The labels with the given pairs, as functions of the state. -/
def labelMap (φ : κ → Y → F2) : (κ → F2 × F2) →ₗ[F2] κ → Y → F2 :=
  F2.linearMap <| .mk' (fun pairs j y => (pairs j).1 * φ j y + (pairs j).2) fun _ _ => by
    funext j y
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    ring

theorem labelMap_apply (pairs : κ → F2 × F2) (j : κ) (y : Y) :
    labelMap φ pairs j y = (pairs j).1 * φ j y + (pairs j).2 := rfl

theorem labelMap_mem (pairs : κ → F2 × F2) (j : κ) : labelMap φ pairs j ∈ label (φ j) :=
  mem_label.2 ⟨_, _, fun _ => rfl⟩

theorem exists_labelMap_eq {b : κ → Y → F2} (h : ∀ j, b j ∈ label (φ j)) : ∃ pairs, labelMap φ pairs = b := by
  choose α β e using fun j => mem_label.1 (h j)
  exact ⟨fun j => (α j, β j), funext fun j => funext fun y => (e j y).symm⟩

/-- The vectors that a linear relation relates to `a` are one of them, chosen linearly, plus any vector related to 0. -/
theorem exists_linearMap_of_total {rel : α → β → Prop}
    (add : ∀ {a b a' b'}, rel a b → rel a' b' → rel (a + a') (b + b')) (total : ∀ a, ∃ b, rel a b) :
    ∃ E : α × β →ₗ[F2] β, ∀ a b, rel a b ↔ ∃ r, E (a, r) = b := by
  have zero : rel 0 0 := by
    obtain ⟨b, h⟩ := total 0
    simpa only [ZModModule.add_self] using add h h
  let graph : Submodule F2 (α × β) :=
    { carrier := {p | rel p.1 p.2}
      zero_mem' := zero
      add_mem' := add
      smul_mem' c p hp := by rcases F2.eq_zero_or_one c with rfl | rfl <;> simpa }
  obtain ⟨choice, chosen⟩ : ∃ choice : α →ₗ[F2] β, ∀ a, rel a (choice a) := by
    obtain ⟨s, hs⟩ := (LinearMap.fst F2 α β ∘ₗ graph.subtype).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 fun a => let ⟨b, h⟩ := total a; ⟨⟨(a, b), h⟩, rfl⟩)
    exact ⟨LinearMap.snd F2 α β ∘ₗ graph.subtype ∘ₗ s, fun a =>
      (congrArg (rel · (s a).1.2) (LinearMap.congr_fun hs a)).mp (s a).2⟩
  obtain ⟨mask, masked, onto⟩ : ∃ mask : β →ₗ[F2] β, (∀ r, rel 0 (mask r)) ∧ ∀ r, rel 0 r → mask r = r := by
    let masks := graph.comap (LinearMap.inr F2 α β)
    obtain ⟨p, hp⟩ := (LinearMap.id : masks →ₗ[F2] masks).exists_extend
    exact ⟨masks.subtype ∘ₗ p, fun r => (p r).2, fun r hr => congrArg Subtype.val (LinearMap.congr_fun hp ⟨r, hr⟩)⟩
  refine ⟨choice.coprod mask, fun a b => ⟨fun h => ⟨choice a + b, ?_⟩, ?_⟩⟩
  · rw [LinearMap.coprod_apply, onto _ (ZModModule.add_self a ▸ add (chosen a) h), add_add_cancel_left]
  · rintro ⟨r, rfl⟩
    simpa using add (chosen a) (masked r)

namespace Replacement

variable {A : ι → Submodule F2 (Y → F2)} (R : Replacement A fun j => label (φ j)) (old : α →ₗ[F2] ι → Y → F2)

/-- The old choice is linear in an input. An encoder gives the new pairs, linearly in the input and some coins. As the
coins vary, it gives all new choices that the replacement allows. -/
def IsEncoder (E : α × (κ → F2 × F2) →ₗ[F2] κ → F2 × F2) : Prop :=
  ∀ x b, R.rel (old x) b ↔ ∃ r, labelMap φ (E (x, r)) = b

theorem exists_encoder (mem : ∀ x i, old x i ∈ A i) : ∃ E, R.IsEncoder old E := by
  obtain ⟨E, hE⟩ := exists_linearMap_of_total (rel := fun x pairs => R.rel (old x) (labelMap φ pairs))
    (fun h h' => by simpa only [map_add] using R.add h h') fun x => by
      obtain ⟨b, h⟩ := R.total _ (mem x)
      obtain ⟨pairs, rfl⟩ := exists_labelMap_eq (R.mem_new h)
      exact ⟨pairs, h⟩
  refine ⟨E, fun x b => ⟨fun h => ?_, fun ⟨r, h⟩ => h ▸ (hE x _).2 ⟨r, rfl⟩⟩⟩
  obtain ⟨pairs, rfl⟩ := exists_labelMap_eq (R.mem_new h)
  exact ((hE x pairs).1 h).imp fun r => congrArg _

variable {R old} {E : α × (κ → F2 × F2) →ₗ[F2] κ → F2 × F2}

theorem IsEncoder.rel (h : R.IsEncoder old E) (x : α) (r : κ → F2 × F2) : R.rel (old x) (labelMap φ (E (x, r))) :=
  (h x _).2 ⟨r, rfl⟩

/-- **Definition 11.1 is met.** The distribution of the new values depends only on the state and the old values. -/
theorem IsEncoder.law_eq [Finite κ] (h : R.IsEncoder old E) {x x' : α} {y : Y} (same : ∀ i, old x' i y = old x i y) :
    (law fun r j => labelMap φ (E (x, r)) j y) = law fun r j => labelMap φ (E (x', r)) j y := by
  -- Some coins for `x'` give the same values as the coins 0 for `x`. By linearity, this shift works for all coins.
  obtain ⟨b, related, same⟩ := R.hides (h.rel x 0) y (old x') (R.mem_old (h.rel x' 0)) same
  obtain ⟨shift, rfl⟩ := (h x' b).1 related
  refine Eq.trans (law_congr fun r => funext fun j => ?_) (law_comp (law_add_right shift) _)
  have : labelMap φ (E ((0, r) + (x, 0))) j y = labelMap φ (E ((0, r) + (x', shift))) j y := by
    simp only [map_add, Pi.add_apply, same]
  simpa only [Prod.mk_add_mk, zero_add, add_zero] using this

end Replacement

end LogDepthKeys
