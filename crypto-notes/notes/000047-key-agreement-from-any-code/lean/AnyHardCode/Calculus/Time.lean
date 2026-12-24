import AnyHardCode.Calculus.Lines

/-! # Rules that let `polytime` work with lines, rounds and derivations -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {α : Type} {α' : Type} {e : α → Tree} {e' : α' → Tree} {c : α → Prop}

section
variable {X : α → Type} [∀ a, Coded (X a)]

theorem bounded_branch (yes : Bounded (sub e c) fun a => X a.1) (no : Bounded (sub e fun a => ¬c a) fun a => X a.1) :
    Bounded e X := by
  obtain ⟨b, ⟨k, hk⟩, hb⟩ := yes
  obtain ⟨b', ⟨k', hk'⟩, hb'⟩ := no
  refine ⟨fun a => ((e a).size + 1) ^ max k k', ⟨_, fun _ => le_rfl⟩, fun a x => ?_⟩
  by_cases h : c a
  · exact (hb ⟨a, h⟩ x).trans ((hk ⟨a, h⟩).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..)))
  · exact (hb' ⟨a, h⟩ x).trans ((hk' ⟨a, h⟩).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..)))

variable {Z : (Σ a, X a) → Type} [∀ p, Coded (Z p)] {μ : ∀ p, Law (Z p)}

theorem draw_branch (hc : PDec e c) (yes : PApprox (ext (sub e c) fun a => X a.1) fun p => μ ⟨p.1.1, p.2⟩)
    (no : PApprox (ext (sub e fun a => ¬c a) fun a => X a.1) fun p => μ ⟨p.1.1, p.2⟩) : PApprox (ext e X) μ :=
  .branch (c := fun p => c p.1) hc.weaken
    (yes.pull (fun p : {p : Σ a, X a // c p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_sub_ext)
    (no.pull (fun p : {p : Σ a, X a // ¬c p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) (ptree_sub_ext (c := fun a => ¬c a)))

theorem draw_pull (h : PApprox (ext e X) μ) {φ : α' → α} (hφ : PTree e' fun a => e (φ a)) :
    PApprox (ext e' fun a => X (φ a)) fun p => μ ⟨φ p.1, p.2⟩ :=
  h.pull (fun p : Σ a, X (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map X)

theorem draw_at (h : PApprox (ext e X) μ) {x : ∀ a, X a} (hx : PTime e x) : PApprox e fun a => μ ⟨a, x a⟩ :=
  h.pull (fun a => ⟨a, x a⟩) hx.ptree_ext

end

variable {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {s : ∀ a, ι a ⊕ κ a}
  {F : α → Type} [∀ a, Field (F a)] [∀ a, Fintype (F a)] [∀ a, Coded (F a)] {u v : ∀ a, F a}

namespace Line.Efficient
variable {A B : ∀ a, Line (F a)}

theorem congr (h : Line.Efficient e A) (eq : ∀ a, B a = A a) : Line.Efficient e B := (funext eq : B = A) ▸ h

theorem pull (h : Line.Efficient e A) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Line.Efficient e' fun a => A (φ a) :=
  ⟨h.bounded.pull φ hφ, (draw_pull h.write hφ :), (draw_pull h.rewrite hφ :)⟩

theorem branch (hc : PDec e c) (yes : Line.Efficient (sub e c) fun a => A a.1)
    (no : Line.Efficient (sub e fun a => ¬c a) fun a => A a.1) : Line.Efficient e A :=
  ⟨bounded_branch (c := c) yes.bounded no.bounded, draw_branch hc yes.write no.write, draw_branch hc yes.rewrite no.rewrite⟩

attribute [ptime] bounded

@[ptime] theorem draw_write (h : Line.Efficient e A) (hv : PTime e v) : PApprox e fun a => (A a).write (v a) :=
  (draw_at h.write hv :)

@[ptime] theorem draw_rewrite {d : ∀ a, (A a).Data} (h : Line.Efficient e A) (hu : PTime e u) (hv : PTime e v)
    (hd : PTime e d) : PApprox e fun a => (A a).rewrite (u a) (v a) (d a) :=
  (draw_at h.rewrite (hu.pair (hv.pair hd)) :)

@[ptime] theorem ite [∀ a, Decidable (c a)] (hc : PDec e c) (hA : Line.Efficient e A) (hB : Line.Efficient e B) :
    Line.Efficient e fun a => if c a then A a else B a :=
  branch hc ((hA.pull Subtype.val ptree_sub).congr fun a => ite_eq_left a.2)
    ((hB.pull Subtype.val ptree_sub).congr fun a => ite_eq_right a.2)

@[ptime] theorem cond {b : α → Bool} (hb : PTime e b) (hA : Line.Efficient e A) (hB : Line.Efficient e B) :
    Line.Efficient e fun a => cond (b a) (A a) (B a) :=
  (ite (c := fun a => b a = true) (.eq hb (.const _)) hA hB).congr fun a => by cases b a <;> rfl

theorem sumCases {f : ∀ a, ι a ⊕ κ a → Line (F a)} (hs : PTime e s)
    (left : Line.Efficient (ext e ι) fun p => f p.1 (.inl p.2)) (right : Line.Efficient (ext e κ) fun p => f p.1 (.inr p.2)) :
    Line.Efficient e fun a => f a (s a) := by
  obtain ⟨c, l, r, hc, hl, hr, isLeft, isRight⟩ := sum_cover hs
  exact branch hc ((left.pull (fun a => ⟨a.1, l a⟩) (ptree_sub.node hl)).congr fun a => congrArg _ (congrFun isLeft a))
    ((right.pull (fun a => ⟨a.1, r a⟩) (ptree_sub.node hr)).congr fun a => congrArg _ (congrFun isRight a))

@[ptime] theorem sumElim {A : ∀ a, ι a → Line (F a)} {B : ∀ a, κ a → Line (F a)} (hs : PTime e s)
    (hA : Line.Efficient (ext e ι) fun p => A p.1 p.2) (hB : Line.Efficient (ext e κ) fun p => B p.1 p.2) :
    Line.Efficient e fun a => Sum.elim (A a) (B a) (s a) :=
  sumCases (f := fun a => Sum.elim (A a) (B a)) hs hA hB

end Line.Efficient

namespace Round.Efficient
variable {R R' : ∀ a, Round (F a)}

theorem congr (h : Round.Efficient e R) (eq : ∀ a, R' a = R a) : Round.Efficient e R' := (funext eq : R' = R) ▸ h

theorem pull (h : Round.Efficient e R) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Round.Efficient e' fun a => R (φ a) :=
  ⟨h.premise.pull φ hφ, h.conclusion.pull φ hφ, h.memo.pull φ hφ, h.request.pull φ hφ, h.answer.pull φ hφ,
    (draw_pull h.ask hφ :), (draw_pull h.relay hφ :), (draw_pull h.reply hφ :), (draw_pull h.read hφ :)⟩

theorem branch (hc : PDec e c) (yes : Round.Efficient (sub e c) fun a => R a.1)
    (no : Round.Efficient (sub e fun a => ¬c a) fun a => R a.1) : Round.Efficient e R :=
  ⟨.branch hc yes.premise no.premise, .branch hc yes.conclusion no.conclusion, bounded_branch (c := c) yes.memo no.memo,
    bounded_branch (c := c) yes.request no.request, bounded_branch (c := c) yes.answer no.answer,
    draw_branch hc yes.ask no.ask, draw_branch hc yes.relay no.relay, draw_branch hc yes.reply no.reply,
    draw_branch hc yes.read no.read⟩

attribute [ptime] premise conclusion memo request answer

@[ptime] theorem draw_ask (h : Round.Efficient e R) (hu : PTime e u) : PApprox e fun a => (R a).ask (u a) :=
  (draw_at h.ask hu :)

@[ptime] theorem draw_relay {d : ∀ a, (R a).premise.Data} (h : Round.Efficient e R) (hd : PTime e d) :
    PApprox e fun a => (R a).relay (d a) :=
  (draw_at h.relay hd :)

@[ptime] theorem draw_reply {s : α → Bool} {q : ∀ a, (R a).Request} (h : Round.Efficient e R) (hs : PTime e s)
    (hu : PTime e u) (hq : PTime e q) : PApprox e fun a => (R a).reply (s a) (u a) (q a) :=
  (draw_at h.reply (hs.pair (hu.pair hq)) :)

@[ptime] theorem draw_read {m : ∀ a, (R a).Memo} {r : ∀ a, (R a).Reply} (h : Round.Efficient e R) (hm : PTime e m)
    (hr : PTime e r) : PApprox e fun a => (R a).read (m a) (r a) :=
  (draw_at h.read (hm.pair hr) :)

@[ptime] theorem dite [∀ a, Decidable (c a)] {R : ∀ a, c a → Round (F a)} {R' : ∀ a, ¬c a → Round (F a)} (hc : PDec e c)
    (yes : Round.Efficient (sub e c) fun a => R a.1 a.2) (no : Round.Efficient (sub e fun a => ¬c a) fun a => R' a.1 a.2) :
    Round.Efficient e fun a => if h : c a then R a h else R' a h :=
  branch hc (yes.congr fun a => dite_eq_left a.2) (no.congr fun a => dite_eq_right a.2)

@[ptime] theorem ite [∀ a, Decidable (c a)] (hc : PDec e c) (yes : Round.Efficient e R) (no : Round.Efficient e R') :
    Round.Efficient e fun a => if c a then R a else R' a :=
  dite hc (yes.pull Subtype.val ptree_sub) (no.pull Subtype.val ptree_sub)

end Round.Efficient

namespace Derivation.Efficient
variable {A B : ∀ a, Line (F a)} {d d' : ∀ a, A a ⊢ B a}

theorem congr (h : Derivation.Efficient e d) (eq : ∀ a, d' a = d a) : Derivation.Efficient e d' :=
  (funext eq : d' = d) ▸ h

theorem pull (h : Derivation.Efficient e d) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Derivation.Efficient e' fun a => d (φ a) :=
  ⟨h.length.pull φ hφ, h.round.pull (fun p : Σ _ : α', ℕ => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => ℕ)⟩

attribute [ptime] length

@[ptime] theorem round_at {j : α → ℕ} (h : Derivation.Efficient e d) (hj : PTime e j) :
    Round.Efficient e fun a => (d a).round (j a) :=
  h.round.pull (fun a => ⟨a, j a⟩) hj.ptree_ext

@[ptime] theorem ofParts {m : α → ℕ} {R : ∀ a, ℕ → Round (F a)} {first : ∀ a, (R a 0).premise = A a}
    {linked : ∀ a j, (R a j).conclusion = (R a (j + 1)).premise} {done : ∀ a j, m a ≤ j → R a j = .id (B a)}
    (hm : PTime e m) (hR : Round.Efficient (ext e fun _ => ℕ) fun p => R p.1 p.2) :
    Derivation.Efficient e fun a => Derivation.mk (m a) (R a) (first a) (linked a) (done a) :=
  ⟨hm, hR⟩

theorem source (h : Derivation.Efficient e d) : Line.Efficient e A :=
  (h.round_at (.const 0)).premise.congr fun a => (d a).first.symm

theorem target (h : Derivation.Efficient e d) : Line.Efficient e B :=
  (h.round_at h.length).premise.congr fun a => (congrArg Round.premise ((d a).done _ le_rfl)).symm

theorem branch (hc : PDec e c) (yes : Derivation.Efficient (sub e c) fun a => d a.1)
    (no : Derivation.Efficient (sub e fun a => ¬c a) fun a => d a.1) : Derivation.Efficient e d :=
  ⟨hc.branch yes.length no.length, .branch (c := fun p => c p.1) hc.weaken
    (yes.round.pull (fun p : {p : Σ _ : α, ℕ // c p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_sub_ext)
    (no.round.pull (fun p : {p : Σ _ : α, ℕ // ¬c p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) (ptree_sub_ext (c := fun a => ¬c a)))⟩

@[ptime] theorem dite [∀ a, Decidable (c a)] {d : ∀ a, c a → (A a ⊢ B a)} {d' : ∀ a, ¬c a → (A a ⊢ B a)} (hc : PDec e c)
    (yes : Derivation.Efficient (sub e c) fun a => d a.1 a.2)
    (no : Derivation.Efficient (sub e fun a => ¬c a) fun a => d' a.1 a.2) :
    Derivation.Efficient e fun a => if h : c a then d a h else d' a h :=
  branch hc (yes.congr fun a => dite_eq_left a.2) (no.congr fun a => dite_eq_right a.2)

theorem sumCases {A B : ∀ a, ι a ⊕ κ a → Line (F a)} {f : ∀ a s, A a s ⊢ B a s} (hs : PTime e s)
    (left : Derivation.Efficient (ext e ι) fun p => f p.1 (.inl p.2))
    (right : Derivation.Efficient (ext e κ) fun p => f p.1 (.inr p.2)) : Derivation.Efficient e fun a => f a (s a) := by
  obtain ⟨c, l, r, hc, hl, hr, isLeft, isRight⟩ := sum_cover hs
  let Q (c : α → Prop) (s : ∀ a : {a // c a}, ι a.1 ⊕ κ a.1) := Derivation.Efficient (sub e c) fun a => f a.1 (s a)
  exact branch hc ((congrArg (Q c) isLeft).mpr (left.pull (fun a => ⟨a.1, l a⟩) (ptree_sub.node hl) :))
    ((congrArg (Q fun a => ¬c a) isRight).mpr (right.pull (fun a => ⟨a.1, r a⟩) (ptree_sub.node hr) :))

end Derivation.Efficient

attribute [polytime] PTime.div_pow

efficient Line.clear by constructor <;> by_parts
efficient Line.blank by constructor <;> by_parts
efficient Round.convert by constructor <;> by_parts
efficient Round.id by polytime

end AnyHardCode
