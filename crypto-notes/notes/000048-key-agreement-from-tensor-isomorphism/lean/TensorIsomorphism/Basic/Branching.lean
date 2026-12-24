import TensorIsomorphism.Basic.Efficiency

/-!
# Efficiency across a choice that changes the types

A schedule chooses a move by a test, and the types of the coins and of the children depend on the move. Here `s a` and
`t a` are the two candidates. Whatever is efficient for both is efficient for the one that is chosen.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography

variable {α : Type} [Coded α] {I : α → Type 1} {c : α → Prop} [DecidablePred c] {s t : ∀ a, I a} {A B : ∀ a, I a → Type}

theorem ptree_ite (hc : PDec enc c) (input output : ∀ a i, A a i → Tree)
    (hs : PTree (fun p : Σ a, A a (s a) => .node (enc p.1) (input _ _ p.2)) fun p => output _ _ p.2)
    (ht : PTree (fun p : Σ a, A a (t a) => .node (enc p.1) (input _ _ p.2)) fun p => output _ _ p.2) :
    PTree (fun p : Σ a, A a (if c a then s a else t a) => .node (enc p.1) (input _ _ p.2)) fun p => output _ _ p.2 := by
  have branch {u v : ∀ a, I a} {d : α → Prop} (same : ∀ a, d a → u a = v a)
      (h : PTree (fun p : Σ a, A a (v a) => .node (enc p.1) (input _ _ p.2)) fun p => output _ _ p.2) :
      PTree (sub (fun p : Σ a, A a (u a) => .node (enc p.1) (input _ _ p.2)) (d ·.1)) fun p => output _ _ p.1.2 := by
    have carry (p : {p : Σ a, A a (u a) // d p.1}) :
        ∃ y : A p.1.1 (v p.1.1), input _ _ y = input _ _ p.1.2 ∧ output _ _ p.1.2 = output _ _ y :=
      same _ p.2 ▸ ⟨p.1.2, rfl, rfl⟩
    choose y inputs outputs using carry
    exact (h.pull (fun p => ⟨p.1.1, y p⟩)
      (PTree.self.congr fun p => congrArg (Complexity.Tree.node _) (inputs p))).congr outputs
  exact (hc.pull Sigma.fst PTree.self.fst).branch (branch (fun _ h => ite_eq_left h) hs)
    (branch (d := (¬c ·)) (fun _ h => ite_eq_right h) ht)

variable [∀ a i, Coded (A a i)] [∀ a i, Coded (B a i)]

theorem polyTime_ite (hc : PDec enc c) (f : ∀ a i, A a i) (hs : PolyTime fun a => f a (s a))
    (ht : PolyTime fun a => f a (t a)) : PolyTime fun a => f a (if c a then s a else t a) :=
  have codes := PTime.ite (f := fun a => enc (f a (s a))) (g := fun a => enc (f a (t a))) hc hs.ptime ht.ptime
  PTime.polyTime (PTree.congr codes fun a => apply_ite (fun i => enc (f a i)) ..)

theorem efficient_ite (hc : PDec enc c) (f : ∀ a i, A a i → B a i) (hs : Efficient fun a => f a (s a))
    (ht : Efficient fun a => f a (t a)) : Efficient fun a => f a (if c a then s a else t a) :=
  efficient_iff.2 (ptree_ite hc (fun _ _ x => enc x) (fun a i x => enc (f a i x)) (efficient_iff.1 hs)
    (efficient_iff.1 ht))

variable (A) in
theorem short_ite (hs : Short fun a => A a (s a)) (ht : Short fun a => A a (t a)) :
    Short fun a => A a (if c a then s a else t a) := by
  obtain ⟨b, hb, first⟩ := short_iff.1 hs
  obtain ⟨d, hd, second⟩ := short_iff.1 ht
  exact short_iff.2 ⟨_, hb.add hd, fun a => iteInduction (motive := fun i => ∀ x : A a i, (enc x).size ≤ b a + d a)
    (fun _ x => le_add_right (first a x)) fun _ x => le_add_left (second a x)⟩

/-- Draw from both laws and keep one sample. -/
theorem nearlySamplable_ite (hc : PDec enc c) (μ : ∀ a i, Law (A a i)) (hs : NearlySamplable fun a => μ a (s a))
    (ht : NearlySamplable fun a => μ a (t a)) : NearlySamplable fun a => μ a (if c a then s a else t a) := by
  have each (a) : ∃ keep : A a (s a) × A a (t a) → A a (if c a then s a else t a),
      (∀ p, enc (keep p) = if c a then enc p.1 else enc p.2) ∧ μ a _ = ((μ a (s a)).prod (μ a (t a))).map keep := by
    cases ‹DecidablePred c› a
    exacts [⟨Prod.snd, fun _ => rfl, (Law.prod_map_snd ..).symm⟩, ⟨Prod.fst, fun _ => rfl, (Law.prod_map_fst ..).symm⟩]
  choose keep codes laws using each
  have time : PTime (ext enc fun a => A a (s a) × A a (t a)) fun p => if c p.1 then enc p.2.1 else enc p.2.2 :=
    .ite hc.weaken PTree.self.snd.fst PTree.self.snd.snd
  exact nearlySamplable_iff.2 ((((nearlySamplable_iff.1 hs).prod (nearlySamplable_iff.1 ht)).map (f := keep)
    (PTree.congr time fun p => codes p.1 p.2)).congr laws)

variable (A) in
theorem written_ite [∀ a i, Bits (A a i)] (hc : PDec enc c) (hs : Written fun a => A a (s a))
    (ht : Written fun a => A a (t a)) : Written fun a => A a (if c a then s a else t a) := by
  obtain ⟨cs, hs⟩ := hs
  obtain ⟨ct, ht⟩ := ht
  -- Choose the codes of the positions together with the candidate.
  let J (a) := Σ i : I a, Coded (Idx (A a i))
  let s' (a) : J a := ⟨s a, cs a⟩
  let t' (a) : J a := ⟨t a, ct a⟩
  let positions (a) (j : J a) : Coded (Idx (A a j.1)) := j.2
  have chosen : Written fun a => A a (if c a then s' a else t' a).1 := ⟨inferInstance,
    (polyTime_ite (s := s') (t := t') hc (fun a j => allOf (Idx (A a j.1))) (PTime.polyTime hs.idx)
      (PTime.polyTime ht.idx)).ptime,
    ptree_ite (s := s') (t := t') hc (fun a j (p : A a j.1 × Idx (A a j.1)) => enc p)
      (fun _ _ p => enc (bit p.2 p.1)) hs.read ht.read,
    ptree_ite (s := s') (t := t') hc (fun a j (x : A a j.1) => enc (bits x)) (fun _ _ x => enc x) hs.write ht.write⟩
  exact (funext fun a => apply_ite Sigma.fst (c a) (s' a) (t' a)).subst
    (motive := fun u : ∀ a, I a => Written fun a => A a (u a)) chosen

end TensorIsomorphism
