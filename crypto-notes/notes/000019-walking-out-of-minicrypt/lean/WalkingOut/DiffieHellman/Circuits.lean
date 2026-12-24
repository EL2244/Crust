import WalkingOut.DiffieHellman.Offsets
import WalkingOut.Staircases.Efficiency

/-!
# The staircase on pairs is efficient

An operation on a pair is two operations on its entries. Bob's rule keeps the offset, and updates it after each mask.
-/

namespace WalkingOut
open Complexity Cryptography
open scoped RightActions
variable {G X α : Type} [Bits G] [Bits X] [Bits α] {D L B C s t : ℕ} {R : Descent G D}

/-- Bob finds his move and his correction from the offset with circuits of size `B`. -/
structure Descent.Sized (R : Descent G D) (B : ℕ) : Prop where
  index : HasCirc R.index B
  correction : HasCirc R.correction B

theorem Descent.Sized.mono (h : R.Sized C) (le : C ≤ B) : R.Sized B := ⟨h.index.mono le, h.correction.mono le⟩

/-- An operation on two pairs, entry by entry, costs twice as much as on the entries. -/
private theorem on_both {f : α × G → α} (size : HasCirc f s) :
    HasCirc (fun p : (α × α) × G × G => (f (p.1.1, p.2.1), f (p.1.2, p.2.2))) (s + s) :=
  (size.comp_proj (by fun_prop)).prodMk (size.comp_proj (by fun_prop))

variable [Group G] [MulAction Gᵐᵒᵖ X]

namespace EfficientAction
variable (h : EfficientAction G X C) {f g : α → G}
include h

theorem mono (le : C ≤ B) : EfficientAction G X B :=
  ⟨h.named, ⟨h.short.1.trans le, h.short.2.trans le⟩, h.mul.mono le, h.inv.mono le, h.act.mono le⟩

theorem product (left : HasCirc f s) (right : HasCirc g t) : HasCirc (fun a => f a * g a) (s + t + C) :=
  HasCirc.comp₂ (φ := (· * ·)) h.mul left right

end EfficientAction

namespace Descent

/-- The new offset, from the old one and the mask. The inverses of the moves are kept in a table. -/
theorem hasCirc_next (group : EfficientAction G X B) (rule : R.Sized B) (moves : D ≤ B) :
    HasCirc (fun p : G × G => R.next p.1 p.2) (11 * B ^ 2) := by
  have offset : HasCirc (fun p : G × G => p.1) 0 := IsProj.id.fst.hasCirc
  have mask : HasCirc (fun p : G × G => p.2) 0 := IsProj.id.snd.hasCirc
  have moved := group.product ((HasCirc.table fun u => (R.move u)⁻¹).comp (rule.index.comp offset)) offset
  have undone := group.product (group.inv.comp (rule.correction.comp offset)) (group.inv.comp mask)
  refine (group.product (group.product undone moved) mask).mono ?_
  grw [Fintype.card_fin, len_fin_le, moves, group.short.1]
  linarith [Nat.le_self_pow two_ne_zero B]

/-- If `B` bounds the costs of the action and of the descent, every part of the staircase on pairs has size `14 B³`. -/
theorem onPairs_efficient [DecidableEq X] (x : X) (group : EfficientAction G X B) (rule : R.Sized B) (moves : D ≤ B)
    (steps : L ≤ B) : (R.onPairs L x).Efficient (14 * B ^ 3) := by
  obtain ⟨elements, points⟩ := group.short
  have named := group.named.2
  have cube := Nat.le_self_pow three_ne_zero B
  have tracked (j : ℕ) (le : j ≤ L) : HasCirc (fun p : (G × G) × (Fin L → (R.onPairs L x).H) =>
      R.trackedOffset p.1 ((R.onPairs L x).earlier p.2 j)) (13 * B ^ 3) := by
    have start : HasCirc (offsetOf (G := G)) (B + 0 + B) :=
      group.product (group.inv.comp_proj IsProj.id.snd) IsProj.id.fst.hasCirc
    have update : HasCirc (fun p : G × G × G => R.next p.1 p.2.1) (11 * B ^ 2) :=
      (hasCirc_next group rule moves).comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.fst)
    refine ((R.onPairs L x).hasCirc_state (update := fun o h => R.next o h.1) start update le).mono ?_
    grw [le, steps]
    linarith
  exact
    { short := by simp only [len_prod]; omega
      product := (on_both group.mul).mono (by omega)
      action := (on_both group.act).mono (by omega)
      test := (HasCirc.decideEq (s := 0) (t := 0) IsProj.id.fst.hasCirc IsProj.id.snd.hasCirc).mono (by omega)
      index := fun j le => (rule.index.comp (tracked j le)).mono (by omega)
      correction := fun j le =>
        (HasCirc.prodMk (s := 0) (IsProj.const 1).hasCirc (rule.correction.comp (tracked j le))).mono (by omega) }

end Descent
end WalkingOut
