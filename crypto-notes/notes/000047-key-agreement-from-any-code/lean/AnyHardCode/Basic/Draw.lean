import Shared.Complexity.PolyTime.Tactic
import Shared.Cryptography.Approximate.Loops
import Shared.Cryptography.Approximate.Permutations

/-! # Sampling to any accuracy

A uniform mask or field element cannot be drawn exactly from fair coins. We describe all protocols with exact draws, show
that these can be approximated to any accuracy in polynomial time (`PApprox`), and pass to fair coins once, at the end. This
file adds a few rules to those of the library. -/

noncomputable section
open Complexity

namespace AnyHardCode
export Cryptography (PApprox PUniform)
end AnyHardCode

variable {α : Type} {e : α → Tree} {X Y Z : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Z a)]
  {c : α → Prop} {ν : ∀ a, Law (Z a)} {s : ∀ a, X a ⊕ Y a}

/-! ## Case distinctions -/

/-- A computed element of a sum is computed on the left or on the right, according to a decidable condition. -/
theorem Complexity.sum_cover (hs : PTime e s) :
    ∃ (c : α → Prop) (l : ∀ a : {a // c a}, X a.1) (r : ∀ a : {a // ¬c a}, Y a.1),
      PDec e c ∧ PTime (sub e c) l ∧ PTime (sub e fun a => ¬c a) r ∧
      (fun a : {a // c a} => s a.1) = (fun a => .inl (l a)) ∧ (fun a : {a // ¬c a} => s a.1) = fun a => .inr (r a) := by
  let c (a : α) : Prop := (s a).isLeft
  choose l hl using fun a : {a // c a} => Sum.isLeft_iff.1 a.2
  choose r hr using fun a : {a // ¬c a} => Sum.isRight_iff.1 (Sum.not_isLeft.1 a.2)
  exact ⟨c, l, r, (PDec.ne hs.getLeft? .none).congr fun a => by simp [c],
    .of_some (hs.getLeft?.restrict.congr fun a => by simp [hl a]),
    .of_some (hs.getRight?.restrict.congr fun a => by simp [hr a]), funext hl, funext hr⟩

namespace Cryptography.PApprox

/-- One draw from `ν a` if `c a` holds, and none otherwise. -/
private theorem guarded (hc : PDec e c) (h : PApprox (sub e c) fun p => ν p.1) :
    PApprox e fun a => Law.pi fun _ : {_u : Unit // c a} => ν a :=
  pi (X := fun a => {_u : Unit // c a}) (f := fun a _ => ν a) (Listed.subtype (p := fun a _ => c a) (.const Unit) hc.weaken)
    (h.pull (fun p : Σ a, {_u : Unit // c a} => ⟨p.1, p.2.2⟩) ptree_ext)

/-- A law can be drawn if it can be drawn in each of two cases. -/
theorem branch (hc : PDec e c) (yes : PApprox (sub e c) fun p => ν p.1) (no : PApprox (sub e fun a => ¬c a) fun p => ν p.1) :
    PApprox e ν := by
  classical
  refine (((guarded hc yes).prod (guarded hc.not no)).map
    (f := fun a p => if h : c a then p.1 ⟨(), h⟩ else p.2 ⟨(), h⟩) (by ptime <;> exact PTree.const .nil)).congr fun a => ?_
  by_cases h : c a
  · simp only [dite_eq_left h]
    rw [← Law.map_map _ Prod.fst fun x : {_u : Unit // c a} → Z a => x ⟨(), h⟩, Law.prod_map_fst, Law.pi_map_apply]
  · simp only [dite_eq_right h]
    rw [← Law.map_map _ Prod.snd fun x : {_u : Unit // ¬c a} → Z a => x ⟨(), h⟩, Law.prod_map_snd, Law.pi_map_apply]

@[ptime] protected theorem dite [∀ a, Decidable (c a)] {f : ∀ a, c a → Law (Z a)} {g : ∀ a, ¬c a → Law (Z a)}
    (hc : PDec e c) (hf : PApprox (sub e c) fun p => f p.1 p.2) (hg : PApprox (sub e fun a => ¬c a) fun p => g p.1 p.2) :
    PApprox e fun a => if h : c a then f a h else g a h :=
  branch hc (hf.congr fun p => dite_eq_left p.2) (hg.congr fun p => dite_eq_right p.2)

@[ptime] theorem optionElim {o : ∀ a, Option (X a)} {f : ∀ a, X a → Law (Z a)} (ho : PTime e o) (hν : PApprox e ν)
    (hf : PApprox (ext e X) fun p => f p.1 p.2) : PApprox e fun a => (o a).elim (ν a) (f a) := by
  have value : PTime (sub e fun a => (o a).isSome) fun a => (o a.1).get a.2 := ho.restrict.optionGet
  refine branch (.eq ho.isSome (.const true))
    ((hf.pull (fun a : {a // (o a).isSome} => ⟨a.1, (o a.1).get a.2⟩) (ptree_sub.node value)).congr fun a => ?_)
    ((hν.pull Subtype.val ptree_sub).congr fun a => ?_)
  · exact congrArg (Option.elim · (ν a.1) (f a.1)) (Option.some_get a.2).symm
  · exact congrArg (Option.elim · (ν a.1) (f a.1)) (Option.not_isSome_iff_eq_none.1 a.2)

/-- This is the rule with which `polytime` splits a match. -/
theorem sumCases {f : ∀ a, X a ⊕ Y a → Law (Z a)} (hs : PTime e s) (left : PApprox (ext e X) fun p => f p.1 (.inl p.2))
    (right : PApprox (ext e Y) fun p => f p.1 (.inr p.2)) : PApprox e fun a => f a (s a) := by
  obtain ⟨c, l, r, hc, hl, hr, isLeft, isRight⟩ := sum_cover hs
  exact branch hc ((left.pull (fun a => ⟨a.1, l a⟩) (ptree_sub.node hl)).congr fun a => congrArg _ (congrFun isLeft a))
    ((right.pull (fun a => ⟨a.1, r a⟩) (ptree_sub.node hr)).congr fun a => congrArg _ (congrFun isRight a))

@[ptime] theorem sumElim {f : ∀ a, X a → Law (Z a)} {g : ∀ a, Y a → Law (Z a)} (hs : PTime e s)
    (hf : PApprox (ext e X) fun p => f p.1 p.2) (hg : PApprox (ext e Y) fun p => g p.1 p.2) :
    PApprox e fun a => Sum.elim (f a) (g a) (s a) :=
  sumCases (f := fun a => Sum.elim (f a) (g a)) hs hf hg

end Cryptography.PApprox

/-! ## Uniform laws -/

namespace Cryptography.PUniform

theorem of_bijective {f : ∀ a, X a → Y a} (h : PUniform e X) (hf : PTime (ext e X) fun p => f p.1 p.2)
    (bijective : ∀ a, Function.Bijective (f a)) : PUniform e Y := by
  obtain ⟨_, _, h⟩ := h
  have (a : α) : Finite (Y a) := .of_surjective _ (bijective a).2
  have (a : α) : Nonempty (Y a) := Nonempty.map (f a) inferInstance
  exact ⟨inferInstance, inferInstance, (h.map hf).congr fun a => (law_bijective (bijective a)).symm⟩

@[polytime] theorem of_listed [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] (h : Listed e X) : PUniform e X := by
  have count : PTime e fun a => Nat.card (X a) - 1 := (PTime.natCard h).pred
  obtain ⟨φ, hφ⟩ := (Listed.fin count.succ).exists_equiv h fun a => (Nat.card_fin _).trans (Nat.sub_add_cancel Nat.card_pos)
  exact (fin count).of_bijective (f := fun a => φ a) hφ.unlam fun a => (φ a).bijective

theorem const (X : Type) [Coded X] [Finite X] [Nonempty X] : PUniform e fun _ => X := of_listed (.const X)

@[polytime] theorem perm_of_listed [∀ a, Fintype (X a)] (h : Listed e X) : PUniform e fun a => Equiv.Perm (X a) := by
  obtain ⟨φ, hφ, -⟩ := h.exists_equivFin
  have computed : PTime e φ := .equiv hφ
  exact (perm (.fintypeCard h)).of_bijective (f := fun a σ => (φ a).trans (Equiv.trans σ (φ a).symm))
    (.equivTrans computed.weaken (.equivTrans .var (.equivSymm computed.weaken))) fun a => (φ a).symm.permCongr.bijective

end Cryptography.PUniform
