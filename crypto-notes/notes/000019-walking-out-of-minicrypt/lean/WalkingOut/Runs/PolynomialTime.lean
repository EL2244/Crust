import WalkingOut.Definitions.Conversation
import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Machine.Circuit
import Shared.Cryptography.Spaces

/-!
# Conversations in polynomial time

Efficiency is proved with the library's calculus of polynomial time. A machine holds its data as binary trees, and
`Coded X` gives such a tree `enc x` for each element of `X`. Every object depends on a parameter `a`, which the machine
is given as the tree `e a`.

* `PTime e f`: a Turing machine computes `f a` in polynomial time. `PTree e f` is the same if `f a` is itself a tree.
* `ext e X`: the machine is given one more argument, of type `X`.
* `PBound e s`: the number `s a` is polynomial. `Bounded e X`: the elements of `X` have polynomial size.
* `Listed e X`: they can be listed in polynomial time. `PRing e X`: they can also be added and multiplied.
* `PSpace e X`: they can be turned into their bit strings and back. This has nothing to do with polynomial space.
* The tactic `ptime` combines the rules that are marked `@[ptime]`.

This file has the rules for Bob's strategies, and shows that a conversation that runs in polynomial time has circuits of
polynomial size.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography

universe u
variable {α : Type u} {e : α → Complexity.Tree} {D X Y : α → Type} [∀ a, Coded (D a)] [∀ a, Coded (X a)]
  [∀ a, Coded (Y a)]

/-! ## Strategies -/

/-- The position of a strategy in the list Stop, Relay, Read, Dummy. -/
def Strategy.kind : Strategy → ℕ
  | .stop _ => 0
  | .relay _ => 1
  | .read => 2
  | .dummy => 3

/-- The subscript `j` of a stop or a relay. -/
def Strategy.subscript : Strategy → ℕ
  | .stop j | .relay j => j
  | .read | .dummy => 0

instance : Coded Strategy := .comap (fun s => (s.kind, s.subscript)) fun s s' same => by
  cases s <;> cases s' <;> simp_all [Strategy.kind, Strategy.subscript]

section
variable {s : α → Strategy} {j : α → ℕ}

@[ptime] theorem ptime_kind (hs : PTime e s) : PTime e fun a => (s a).kind := PTree.fst hs
@[ptime] theorem ptime_subscript (hs : PTime e s) : PTime e fun a => (s a).subscript := PTree.snd hs
@[ptime] theorem ptime_stop (hj : PTime e j) : PTime e fun a => Strategy.stop (j a) := (PTime.const (0 : ℕ)).pair hj
@[ptime] theorem ptime_relay (hj : PTime e j) : PTime e fun a => Strategy.relay (j a) := (PTime.const (1 : ℕ)).pair hj

@[ptime] theorem ptime_sends {stair relayed top : ∀ a, X a} (hs : PTime e s) (hj : PTime e j) (hstair : PTime e stair)
    (hrelayed : PTime e relayed) (htop : PTime e top) :
    PTime e fun a => (s a).sends (j a) (stair a) (relayed a) (top a) := by
  have branches : PTime e fun a =>
      if (s a).kind = 0 then (if j a ≤ (s a).subscript then stair a else top a)
      else if (s a).kind = 1 then
        (if j a < (s a).subscript then stair a else if j a = (s a).subscript then relayed a else top a)
      else stair a := by ptime
  exact branches.congr fun a => by cases s a <;> rfl

@[ptime] theorem ptime_guess {z : α → Bool} (hs : PTime e s) (hz : PTime e z) : PTime e fun a => (s a).guess (z a) := by
  have branches : PTime e fun a => if (s a).kind = 0 then true else if (s a).kind = 1 then false else z a := by ptime
  exact branches.congr fun a => by cases s a <;> rfl

@[ptime] theorem ptime_stopsAndRelays (hj : PTime e j) : PTime e fun a => stopsAndRelays (j a) := by
  unfold stopsAndRelays
  ptime

end

@[ptime] theorem ptime_strategy {l : α → List Strategy} {p : ∀ a, Plan (l a)} (hl : PTime e l) (hp : PTime e p) :
    PTime e fun a => (p a).strategy :=
  PTime.getElem (h := fun a => (p a).isLt) ((PTime.const Strategy.read).cons hl) hp.finVal

@[ptime] theorem ptime_before {r : α → ℕ} {t : ∀ a, Fin (r a)} (ht : PTime e t) : PTime e fun a => before (t a) :=
  ht.finVal.subNat (.const 1)

@[ptime] theorem ptime_optionAny {o : ∀ a, Option (X a)} {p : ∀ a, X a → Bool} (ho : PTime e o)
    (hp : PTime (ext e X) fun x => p x.1 x.2) : PTime e fun a => (o a).any (p a) :=
  (ho.optionElim (.const false) hp).congr fun a => by cases o a <;> rfl

/-! ## Bit strings and circuits -/

attribute [ptime] PSpace.idx

section
variable [∀ a, Bits (X a)] [positions : ∀ a, Coded (Idx (X a))]

/-- If `y` is written as `φ y`, it is enough that each of the two can be computed from the other. -/
theorem pspace_comap (φ : ∀ a, Y a → X a) (h : PSpace e X) (there : PTime (ext e Y) fun p => φ p.1 p.2)
    (back : PTime (fun p : Σ a, Y a => ext e X ⟨p.1, φ p.1 p.2⟩) fun p => p.2) :
    @PSpace α e Y (fun a => .comap (φ a)) _ positions :=
  have read : PTime (ext e fun a => Y a × Idx (X a)) fun p => bit p.2.2 (φ p.1 p.2.1) :=
    .bit (h.read.pull _ ptree_ext) PTime.var.snd (there.substAlong _ ptree_ext PTime.var.fst)
  have write : PTime (fun p : Σ a, Y a => .node (e p.1) (enc (bits (φ p.1 p.2)))) fun p => p.2 :=
    back.pull (fun p => p) (PTree.self.fst.node (PTime.pull h.write (fun p : Σ a, Y a => ⟨p.1, φ p.1 p.2⟩) .self))
  @PSpace.mk α e Y (_) _ (_) h.idx read write

/-- A map that takes polynomial time has circuits of polynomial size. Any short data `d` can be wired into them. -/
theorem circuits_of_ptime [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] (f : ∀ a, D a → X a → Y a)
    (time : PTime (ext (ext e D) fun x => X x.1) fun x => f x.1.1 x.1.2 x.2) (data : Bounded e D)
    (input : PSpace e X) (output : PSpace e Y) : ∃ s, PBound e s ∧ ∀ a d, HasCirc (f a d) (s a) := by
  obtain ⟨s, polynomial, circuit⟩ :=
    PTime.hasCirc (f := fun p : Σ a, D a => f p.1 p.2) time (input.pull _ ptree_ext) (output.pull _ ptree_ext)
  obtain ⟨t, polynomial, le⟩ := polynomial.exists_forall_le data
  exact ⟨t, polynomial, fun a d => (circuit ⟨a, d⟩).mono (le ⟨a, d⟩)⟩

end

/-! ## Conversations -/

variable {r : α → ℕ} {A B I Q R : α → Type} [∀ a, Coded (A a)] [∀ a, Coded (B a)] [∀ a, Coded (I a)] [∀ a, Coded (Q a)]
  [∀ a, Coded (R a)]

/-- All four steps of a family of conversations run in polynomial time. -/
structure PConversation (e : α → Complexity.Tree) (C : ∀ a, Conversation (r a) (A a) (B a) (I a) (Q a) (R a)) :
    Prop where
  opening : PTime (ext e B) fun p => (C p.1).opening p.2
  request : PTime (ext e fun a => Fin (r a) × B a × Option (R a)) fun p => (C p.1).request p.2.1 p.2.2
  answer : PTime (ext e fun a => Fin (r a) × (Bool × A a) × I a × Q a) fun p => (C p.1).answer p.2.1 p.2.2
  guess : PTime (ext e fun a => B a × Option (R a)) fun p => (C p.1).guess p.2

variable [∀ a, Bits (A a)] [∀ a, Bits (B a)] [∀ a, Bits (I a)] [∀ a, Bits (Q a)] [∀ a, Bits (R a)]
  [∀ a, Coded (Idx (A a))] [∀ a, Coded (Idx (B a))] [∀ a, Coded (Idx (I a))] [∀ a, Coded (Idx (Q a))]
  [∀ a, Coded (Idx (R a))] {C : ∀ a, Conversation (r a) (A a) (B a) (I a) (Q a) (R a)}

/-- **A conversation that runs in polynomial time has polynomial size.** -/
theorem PConversation.sized (h : PConversation e C) (hr : PTime e r) (hA : PSpace e A) (hB : PSpace e B)
    (hI : PSpace e I) (hQ : PSpace e Q) (hR : PSpace e R) : ∃ s, PBound e s ∧ ∀ a, ∀ T ≥ s a, (C a).Sized T := by
  obtain ⟨_, _, _, _⟩ := h
  have rounds := (Listed.fin hr).bounded
  have lengths : PBound e fun a => len (A a) + len (B a) + len (I a) + len (Q a) + len (R a) := by ptime
  obtain ⟨s₁, bound₁, opening⟩ := PTime.hasCirc (f := fun a => (C a).opening) (by ptime) hB hI
  obtain ⟨s₂, bound₂, request⟩ := circuits_of_ptime (fun a => (C a).request) (by ptime) rounds (by ptime) hQ
  obtain ⟨s₃, bound₃, answer⟩ := circuits_of_ptime (fun a => (C a).answer) (by ptime) rounds (by ptime) hR
  obtain ⟨s₄, bound₄, guess⟩ := PTime.hasCirc (e := e) (f := fun a => (C a).guess) (by ptime) (by ptime) (.const Bool)
  refine ⟨_, (((lengths.add bound₁).add bound₂).add bound₃).add bound₄, fun a T large => ?_⟩
  exact ⟨by omega, (opening a).mono (by omega), fun t => (request a t).mono (by omega),
    fun t => (answer a t).mono (by omega), (guess a).mono (by omega)⟩

end WalkingOut
