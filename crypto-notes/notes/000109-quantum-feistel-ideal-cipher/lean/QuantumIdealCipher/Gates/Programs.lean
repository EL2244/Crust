import QuantumIdealCipher.Gates.Instructions

/-! # Polynomial-time programs

A family of programs runs in polynomial time if its loops have polynomial length and the functions in its instructions
are computed in polynomial time. There is one rule for each instruction, and the tactic `ptime` applies them. -/

noncomputable section
namespace QuantumIdealCipher
open Complexity Machine

instance {σ : Shape} {V : Type} [Coded σ.Tag] [Coded V] : Coded (Point σ V) :=
  .comap (fun z : Point σ V => (z.back, z.tag, z.word)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

/-- `PTime₂ e E C f` says that `f a x c` is computed in polynomial time from the parameters `a`, from `x : E a` and from
`c : C a`. -/
scoped macro "PTime₂ " e:term:max E:term:max C:term:max f:term:max : term =>
  `(PTime (ext (ext $e $E) fun x => $C x.1) fun x => $f x.1.1 x.1.2 x.2)

/-- The same with a third argument, the outcomes of some tests with names in `I a`. -/
scoped macro "PTime₃ " e:term:max E:term:max C:term:max I:term:max f:term:max : term =>
  `(PTime (ext (ext (ext $e $E) fun x => $C x.1) fun x => $I x.1.1 → Bool) fun x => $f x.1.1.1 x.1.1.2 x.1.2 x.2)

set_option hygiene false in
/-- `family% P` is `P` for all parameters `α` with the code `e`, and all families `σ`, `C`, `W`, `E` of shapes and coded
types. These cannot be fixed once and for all, since the index of a loop joins the parameters. -/
local macro "family% " P:term : term =>
  `(∀ {α : Type} {e : α → Complexity.Tree} {σ : α → Shape} {C W E : α → Type} [∀ a, Coded (σ a).Tag]
    [∀ a, Coded (C a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (E a)], $P)

/-- `PProgram e p` says that the program `p a` runs in time polynomial in `a`. -/
inductive PProgram : ∀ {α : Type} (_ : α → Complexity.Tree) {σ : α → Shape} {C W E : α → Type} [∀ a, Coded (σ a).Tag]
    [∀ a, Coded (C a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (E a)],
    (∀ a, Program (σ a) (C a) (W a) (E a)) → Prop
  | skip : family% PProgram e fun a => (.skip : Program (σ a) (C a) (W a) (E a))
  | seq : family% ∀ {p q : ∀ a, Program (σ a) (C a) (W a) (E a)},
      PProgram e p → PProgram e q → PProgram e fun a => .seq (p a) (q a)
  | inv : family% ∀ {p : ∀ a, Program (σ a) (C a) (W a) (E a)}, PProgram e p → PProgram e fun a => (p a).inv
  | each : family% ∀ {ι : α → Type} [∀ a, Coded (ι a)] {l : ∀ a, List (ι a)}
      {body : ∀ a, ι a → Program (σ a) (C a) (W a) (E a)},
      Bounded e ι → PTime e l → (PProgram (ext e ι) fun x => body x.1 x.2) → PProgram e fun a => .each (l a) (body a)
  | call : family% ∀ {E' : α → Type} [∀ a, Coded (E' a)] {p : ∀ a, Program (σ a) (C a) (W a) (E' a)}
      {f : ∀ a, E a → E' a},
      PProgram e p → (PTime (ext e E) fun x => f x.1 x.2) → PProgram e fun a => (p a).call (f a)
  | when : family% ∀ {cond : ∀ a, E a → C a → Bool} {p : ∀ a, Program (σ a) (C a) (W a) (E a)},
      PTime₂ e E C cond → PProgram e p → PProgram e fun a => .when (cond a) (p a)
  | control : family% ∀ {f undo : ∀ a, E a → C a → C a}, PTime₂ e E C f → PTime₂ e E C undo →
      PProgram e fun a => (.control (f a) (undo a) : Program (σ a) (C a) (W a) (E a))
  | assign : family% ∀ {M undo : ∀ a, E a → C a → W a → Form (W a)}, PTime₂ e E C M → PTime₂ e E C undo →
      PProgram e fun a => (.assign (M a) (undo a) : Program (σ a) (C a) (W a) (E a))
  | draw : family% ∀ {i : ∀ a, W a}, PTime e i → PProgram e fun a => (.draw (i a) : Program (σ a) (C a) (W a) (E a))
  | query : family% ∀ {point : ∀ a, E a → C a → Option (Point (σ a) (Form (W a)))}
      {target : ∀ a, Fin (σ a).width → W a},
      PTime₂ e E C point → PTime e target → PProgram e fun a => .query (point a) (target a)
  | observe : family% ∀ {I J : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)]
      {kind : TestKind} {test : ∀ a, E a → C a → I a → Form (W a)} {before after : ∀ a, E a → C a → (I a → Bool) → J a}
      {body : ∀ a, Program (σ a) (C a) (W a) (E a × J a)},
      Listed e I → Stored e J → PTime₂ e E C test → PTime₃ e E C I before → PTime₃ e E C I after → PProgram e body →
      PProgram e fun a => .observe kind (test a) (before a) (after a) (body a)

attribute [ptime] PProgram.skip PProgram.seq PProgram.inv PProgram.each PProgram.call PProgram.when PProgram.control
  PProgram.assign PProgram.draw PProgram.query PProgram.observe

/-! ## Query points -/

variable {α : Type} {e : α → Complexity.Tree} {σ : α → Shape} {V : α → Type} [∀ a, Coded (σ a).Tag] [∀ a, Coded (V a)]
  {z : ∀ a, Point (σ a) (V a)}

theorem ptime_point_iff : PTime e z ↔ PTime e fun a => ((z a).back, (z a).tag, (z a).word) := Iff.rfl

@[ptime] theorem ptime_point_back (h : PTime e z) : PTime e fun a => (z a).back := (ptime_point_iff.1 h).fst

@[ptime] theorem ptime_point_tag (h : PTime e z) : PTime e fun a => (z a).tag := (ptime_point_iff.1 h).snd.fst

@[ptime] theorem ptime_point_word (h : PTime e z) : PTime e fun a => (z a).word := (ptime_point_iff.1 h).snd.snd

@[ptime] theorem ptime_point {back : α → Bool} {tag : ∀ a, (σ a).Tag} {word : ∀ a, (σ a).Arg → V a}
    (hb : PTime e back) (ht : PTime e tag) (hw : PTime e word) : PTime e fun a => Point.mk (back a) (tag a) (word a) :=
  ptime_point_iff.2 (hb.pair (ht.pair hw))

end QuantumIdealCipher
