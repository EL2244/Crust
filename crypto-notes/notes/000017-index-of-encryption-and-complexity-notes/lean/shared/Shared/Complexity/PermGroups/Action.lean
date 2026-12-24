import Shared.Algebra.Groups.Alternating
import Shared.Algebra.Groups.Sign
import Shared.Complexity.PermGroups.Coding
import Shared.Complexity.PermGroups.LocalSearch
import Shared.Complexity.PolyTime.Calculus.Matrix

/-! Single permutations in polynomial time: building them, and applying them to points, pairs, tuples and sets. -/

noncomputable section

open Complexity Equiv PermGroups Pointwise

variable {α : Type} {e : α → Tree} {V W X Y : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, Coded (W a)]
  [∀ a, Fintype (W a)] [∀ a, Coded (X a)] [∀ a, MulAction (Perm (V a)) (X a)] [∀ a, Coded (Y a)]
  [∀ a, MulAction (Perm (V a)) (Y a)] {g : ∀ a, Perm (V a)}

namespace Complexity

@[ptime] theorem Bounded.permutations (h : Listed e V) : Bounded e fun a => Perm (V a) := .equiv h h.bounded

theorem PTime.permApply {v : ∀ a, V a} (hg : PTime e g) (hv : PTime e v) : PTime e fun a => g a (v a) :=
  PTime.app (fun a => ⇑(g a)) v hg.equivCoe hv

@[ptime] theorem PTime.permSMul {x : ∀ a, X a} (h : PAct e V X) (hg : PTime e g) (hx : PTime e x) :
    PTime e fun a => g a • x a :=
  PTime.pull h (fun a => ⟨a, g a, x a⟩) (PTree.self.node (hg.pair hx))

@[ptime] theorem PTime.permCongr {φ : ∀ a, V a ≃ W a} (hφ : PTime e φ) (hg : PTime e g) :
    PTime e fun a => (φ a).permCongr (g a) := (hφ.equivSymm.equivTrans hg).equivTrans hφ

@[ptime] theorem PTime.permSumCongr {h : ∀ a, Perm (W a)} (hg : PTime e g) (hh : PTime e h) :
    PTime e fun a => Equiv.sumCongr (g a) (h a) :=
  have := hg.equivCoe.listed
  have := hh.equivCoe.listed
  .equiv (PTime.sumElimTable (f := fun a v => Sum.inl (g a v)) (g := fun a w => Sum.inr (h a w)) (by polytime)
    (by polytime))

@[ptime] theorem PTime.permOfSubtype {p : ∀ a, V a → Prop} [∀ a, DecidablePred (p a)] {σ : ∀ a, Perm (Subtype (p a))}
    (hV : Listed e V) (hp : PDec (ext e V) fun x => p x.1 x.2) (hσ : PTime e σ) :
    PTime e fun a => Perm.ofSubtype (σ a) :=
  .equiv (PTime.congr (f := fun a v => if h : p a v then (σ a ⟨v, h⟩).1 else v) (by polytime) fun a =>
    funext fun v => by
      by_cases h : p a v
      · simpa [h] using Perm.ofSubtype_apply_coe (σ a) ⟨v, h⟩
      · simpa [h] using Perm.ofSubtype_apply_of_not_mem (σ a) h)

variable [∀ a, DecidableEq (V a)]

@[ptime] theorem PTime.threeCycle {u v w : ∀ a, V a} (hV : Listed e V) (hu : PTime e u) (hv : PTime e v)
    (hw : PTime e w) : PTime e fun a => Perm.threeCycle (u a) (v a) (w a) := by
  unfold Perm.threeCycle
  polytime

/-- The sign is found by sorting with transpositions. -/
theorem PDec.sign_eq_one (hg : PTime e g) : PDec e fun a => Perm.sign (g a) = 1 := by
  have hV := hg.equivCoe.listed
  have small : SmallIf e fun a (s : Perm (V a) × Bool) => Perm.sign (g a) = if s.2 then s.1.sign else -s.1.sign :=
    .of_bounded (by polytime)
  obtain ⟨s, hs, done⟩ := small.local_search (fun a => (g a, true))
    (fun _ s => (Finset.univ.filter fun v => s.1 v ≠ v).image fun v => (swap v (s.1 v) * s.1, !s.2))
    (fun _ s => s.1.support.card) (by polytime) (by polytime)
    ((PTime.fintypeCard hV).pbound.of_le fun _ => Finset.card_le_univ _) (by simp) fun a s inv t ht => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      have moved : s.1 v ≠ v := (Finset.mem_filter.1 hv).2
      exact ⟨by cases h : s.2 <;> simp [inv, h, Perm.sign_swap moved.symm], Perm.card_support_swap_mul moved⟩
  refine (PDec.eq hs.snd (.const true)).congr fun a => ?_
  have one : (s a).1 = 1 := Equiv.ext (by simpa [Finset.filter_eq_empty_iff] using (done a).2)
  rw [(done a).1, one, map_one]
  cases (s a).2 <;> decide

@[ptime] theorem PDec.mem_alternatingGroup (hg : PTime e g) : PDec e fun a => g a ∈ alternatingGroup (V a) :=
  .sign_eq_one hg

end Complexity

namespace PermGroups

@[ptime] theorem PAct.self : PAct e V V := PTime.permApply PTime.var.fst PTime.var.snd

@[ptime] theorem PAct.prod (h : PAct e V X) (h' : PAct e V Y) : PAct e V fun a => X a × Y a :=
  show PTime (ext e fun a => Perm (V a) × X a × Y a) fun p => (p.2.1 • p.2.2.1, p.2.1 • p.2.2.2) by polytime

@[ptime] theorem PAct.list (h : PAct e V X) : PAct e V fun a => List (X a) :=
  show PTime (ext e fun a => Perm (V a) × List (X a)) fun p => p.2.2.map (p.2.1 • ·) by polytime

@[ptime] theorem PAct.finset [∀ a, DecidableEq (X a)] (h : PAct e V X) : PAct e V fun a => Finset (X a) :=
  show PTime (ext e fun a => Perm (V a) × Finset (X a)) fun p => p.2.2.image (p.2.1 • ·) by polytime

@[ptime] theorem PAct.pi (hW : Listed e W) (h : PAct e V X) : PAct e V fun a => W a → X a :=
  show PTime (ext e fun a => Perm (V a) × (W a → X a)) fun p w => p.2.1 • p.2.2 w by polytime

end PermGroups
