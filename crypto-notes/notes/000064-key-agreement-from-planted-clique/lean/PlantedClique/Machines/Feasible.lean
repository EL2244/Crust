import PlantedClique.Machines.Parties
import Shared.Complexity.PolyTime
import Shared.Cryptography.Approximate

/-!
# Experiments that two machines can carry out

An experiment is *feasible* if two polynomial-time parties can carry it out. To show this, begin with `Feasible.start`
and go through the protocol step by step, with `.alice`, `.bob`, `.aliceSends`, `.bobSends` and `.call`. The output of a
party so far is its *memory*. Each step pairs the memory with what the party has just learned, and Eve's view with what
has just been sent. At the end, `.finish` computes the outputs from the memories.

The notation for polynomial time is explained in `Machines.lean`.
-/

noncomputable section

namespace PlantedClique

open Complexity Cryptography Machines

variable {α : Type} {e : α → Tree} {r : α → ℕ} {I I' S S' U U' V W X X' Y Y' Z Z' : α → Type}
  [∀ a, Coded (I a)] [∀ a, Finite (I a)] [∀ a, Coded (I' a)] [∀ a, Finite (I' a)] [∀ a, Coded (S a)]
  [∀ a, Coded (S' a)] [∀ a, Coded (U a)] [∀ a, Coded (U' a)] [∀ a, Coded (X a)] [∀ a, Coded (X' a)] [∀ a, Coded (Y a)]
  [∀ a, Coded (Y' a)] [∀ a, Coded (Z a)] [∀ a, Coded (Z' a)] [∀ a, Bits (V a)] [∀ a, Bits (W a)]

/-! ## Efficient parties -/

/-- The party has short messages and short states, and each of its steps takes polynomial time. -/
structure Machines.Party.Efficient (e : α → Tree) (A : ∀ a, Party (I a) (S a) (X a) (Y a)) : Prop where
  /-- A machine can list the positions in a message. -/
  positions : Listed e I
  /-- All states have codes of polynomial length. -/
  short : Bounded e S
  /-- A machine computes the first state from the input. -/
  start : PTime (ext e X) fun p => (A p.1).start p.2
  /-- Given a round and a state, it draws the new state and the message, to any precision. -/
  speak : PApprox (ext e fun a => ℕ × S a) fun p => (A p.1).speak p.2.1 p.2.2
  /-- Given a round, a state and the other party's message, it computes the next state. -/
  hear : PTime (ext e fun a => ℕ × S a × (I a → Bool)) fun p => (A p.1).hear p.2.1 p.2.2.1 p.2.2.2
  /-- It computes the output from the last state. -/
  output : PTime (ext e S) fun p => (A p.1).output p.2

/-! Each construction of `Parties.lean` makes efficient parties from efficient parts. -/

namespace Machines.Party.Efficient

variable {A : ∀ a, Party (I a) (S a) (X a) (Y a)}

theorem pull (h : Efficient e A) {β : Type} {e' : β → Tree} (φ : β → α) (hφ : PTree e' fun b => e (φ b)) :
    Efficient e' fun b => A (φ b) where
  positions := h.positions.pull φ hφ
  short := h.short.pull φ hφ
  start := h.start.pull _ (hφ.ext_map X)
  speak := h.speak.pull _ (hφ.ext_map fun a => ℕ × S a)
  hear := h.hear.pull _ (hφ.ext_map fun a => ℕ × S a × (I a → Bool))
  output := h.output.pull _ (hφ.ext_map S)

theorem adapt (h : Efficient e A) (f : ∀ a, U a → X a) (g : ∀ a, Y a → Z a)
    (hf : PTime (ext e U) fun p => f p.1 p.2 := by ptime) (hg : PTime (ext e Y) fun p => g p.1 p.2 := by ptime) :
    Efficient e fun a => (A a).adapt (f a) (g a) := by
  cases h
  dsimp only [Party.adapt]
  constructor <;> ptime

theorem step (μ : ∀ a, X a → Law (Z a)) (m : ∀ a, X a → I a → Bool) (blank : ∀ a, X a → Z a) (positions : Listed e I)
    (old : Bounded e X := by ptime) (new : Bounded e Z := by ptime)
    (hμ : PApprox (ext e X) fun p => μ p.1 p.2 := by ptime) (hm : PTime (ext e X) fun p => m p.1 p.2 := by ptime)
    (hblank : PTime (ext e X) fun p => blank p.1 p.2 := by ptime) :
    Efficient e fun a => Party.step (μ a) (m a) (blank a) := by
  unfold Party.step
  constructor <;> ptime

theorem andThen (h : Efficient e A) {k : α → ℕ} (hk : PTime e k) {A' : ∀ a, Party (I' a) (S' a) (Y a) (Z a)}
    (h' : Efficient e A') : Efficient e fun a => (A a).andThen (k a) (A' a) := by
  cases h
  cases h'
  unfold Party.andThen
  constructor <;> ptime

theorem pi {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {I S X Y : (Σ a, ι a) → Type} [∀ p, Coded (I p)]
    [∀ p, Finite (I p)] [∀ p, Coded (S p)] [∀ p, Coded (X p)] [∀ p, Coded (Y p)]
    {A : ∀ p, Party (I p) (S p) (X p) (Y p)} (h : Efficient (ext e ι) A) (few : Listed e ι) :
    Efficient e fun a => Party.pi fun i => A ⟨a, i⟩ := by
  cases h
  unfold Party.pi
  constructor <;> ptime

end Machines.Party.Efficient

/-! ## Feasible experiments -/

/-- Some two efficient parties carry out the experiment `F a` in `k a` rounds. -/
inductive FeasibleIn (e : α → Tree) (k : α → ℕ) (F : ∀ a, X a → Y a → Law (V a × X' a × Y' a)) : Prop
  | intro {I S T : α → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)] [∀ a, Coded (S a)] [∀ a, Coded (T a)]
    {A : ∀ a, Party (I a) (S a) (X a) (X' a)} {B : ∀ a, Party (I a) (T a) (Y a) (Y' a)}
    (alice : Party.Efficient e A) (bob : Party.Efficient e B) (works : ∀ a, CarryOut (A a) (B a) (k a) (F a))

/-- Two efficient parties can carry out the experiment `F a` in `O(r a)` rounds, provided that they can compute `r a`.
They need this number to know in which round one part of a protocol ends and the next begins. -/
def Feasible (e : α → Tree) (r : α → ℕ) (F : ∀ a, X a → Y a → Law (V a × X' a × Y' a)) : Prop :=
  PTime e r → ∃ c, FeasibleIn e (fun a => c * (r a + 1)) F

namespace Feasible

variable {F : ∀ a, X a → Y a → Law (V a × X' a × Y' a)}

/-- The parameter may be computed from another one. -/
theorem pull (h : Feasible e r F) {β : Type} {e' : β → Tree} (φ : β → α) (hφ : PTree e' fun b => e (φ b))
    (hr : PTime e r) : Feasible e' (fun b => r (φ b)) fun b => F (φ b) := fun _ => by
  obtain ⟨c, hA, hB, works⟩ := h hr
  exact ⟨c, hA.pull φ hφ, hB.pull φ hφ, fun b => works (φ b)⟩

/-- The parties change roles. -/
theorem swap (h : Feasible e r F) :
    Feasible e r fun a y x => (F a x y).map fun (view, x, y) => (view, y, x) := fun hr => by
  obtain ⟨c, hA, hB, works⟩ := h hr
  exact ⟨c, hB, hA, fun a => (works a).swap⟩

/-- Polynomially many experiments run side by side. -/
theorem pi {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {V X X' Y Y' : ∀ a, ι a → Type} [∀ a i, Bits (V a i)]
    [∀ a i, Coded (X a i)] [∀ a i, Coded (X' a i)] [∀ a i, Coded (Y a i)] [∀ a i, Coded (Y' a i)]
    (F : ∀ a i, X a i → Y a i → Law (V a i × X' a i × Y' a i))
    (h : Feasible (ext e ι) (fun p => r p.1) fun p => F p.1 p.2) (few : Listed e ι := by ptime) :
    Feasible e r fun a (x : ∀ i, X a i) (y : ∀ i, Y a i) => (Law.pi fun i => F a i (x i) (y i)).map unzip := by
  intro hr
  obtain ⟨c, hA, hB, works⟩ := h hr.weaken
  exact ⟨c, hA.pi few, hB.pi few, fun a => .pi fun i => works ⟨a, i⟩⟩

/-- Alice sends the message `m` and draws a value from `μ`. She outputs the value, and Bob the message. -/
theorem step (μ : ∀ a, X a → Law (Z a)) (m : ∀ a, X a → I a → Bool) (positions : Listed e I) (old : Bounded e X)
    (new : Bounded e Z) (hμ : PApprox (ext e X) fun p => μ p.1 p.2) (hm : PTime (ext e X) fun p => m p.1 p.2) :
    Feasible e r fun a x (_ : Unit) => (μ a x).map fun z => (m a x, z, m a x) := fun _ => by
  -- Any output of the sampler serves as Alice's blank value. Bob draws nothing and sends zeros.
  obtain ⟨_, sampler, -⟩ := hμ.exists_sample (.const 0)
  obtain ⟨blank, hblank, -⟩ := sampler.exists_ptime
  have alice := Party.Efficient.step μ m (fun a x => blank ⟨a, x⟩) positions old new hμ hm hblank
  have bob := Party.Efficient.step (fun _ (_ : Unit) => .pure ()) (fun _ _ _ => false) (fun _ _ => ()) positions
  refine ⟨1, alice.adapt (fun _ x => x) (fun _ (z, _) => z), bob.adapt (fun _ y => y) (fun _ (_, heard) => heard),
    fun a => ?_⟩
  rw [one_mul]
  exact (carryOut_step ..).adapt (view := fun sent => (sent, fun _ => false)) (by fun_prop) fun _ _ => rfl

/-! ## Going through a protocol step by step -/

/-- At first each party knows its input, and Eve knows nothing. -/
theorem start (e : α → Tree) (r : α → ℕ) (X Y : α → Type) [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
    (hX : Bounded e X := by ptime) (hY : Bounded e Y := by ptime) :
    Feasible e r fun a (x : X a) (y : Y a) => Law.pure ((), x, y) := fun _ => by
  let idle (X : Type) : Party Empty X X X :=
    { start x := x, speak _ x := .pure (x, fun _ => false), hear _ x _ := x, output x := x }
  have efficient {X : α → Type} [∀ a, Coded (X a)] (short : Bounded e X) : Party.Efficient e fun a => idle (X a) := by
    unfold idle
    constructor <;> ptime
  refine ⟨0, efficient hX, efficient hY, fun a => ?_⟩
  rw [zero_mul]
  exact ⟨fun _ => .silence, fun _ _ => .const _, fun _ _ => rfl⟩

/-- The parties compute their outputs `f` and `g`. They have then carried out any experiment `G` that has the same
outputs, and from whose view the messages can be read off. -/
theorem finish (h : Feasible e r F) {G : ∀ a, X a → Y a → Law (W a × Z a × Z' a)} (view : ∀ a, W a → V a)
    (f : ∀ a, X' a → Z a) (g : ∀ a, Y' a → Z' a) (eq : ∀ a x y,
      ((F a x y).map fun (v, x, y) => (v, f a x, g a y)) = (G a x y).map fun (w, outputs) => (view a w, outputs))
    (hf : PTime (ext e X') fun p => f p.1 p.2 := by ptime) (hg : PTime (ext e Y') fun p => g p.1 p.2 := by ptime)
    (free : ∀ a, IsProj (view a) := by intro; fun_prop) : Feasible e r G := fun hr => by
  obtain ⟨c, hA, hB, works⟩ := h hr
  exact ⟨c, hA.adapt (fun _ x => x) f, hB.adapt (fun _ y => y) g, fun a => (works a).adapt (free a) (eq a)⟩

/-- The parties carry out another experiment `G`, on inputs `f` and `g` that they compute from their memories. -/
theorem call (h : Feasible e r F) {G : ∀ a, U a → U' a → Law (W a × Z a × Z' a)} (hG : Feasible e r G)
    (f : ∀ a, X' a → U a) (g : ∀ a, Y' a → U' a) (hf : PTime (ext e X') fun p => f p.1 p.2 := by ptime)
    (hg : PTime (ext e Y') fun p => g p.1 p.2 := by ptime) :
    Feasible e r fun a x y => (F a x y).bind fun (view, x, y) =>
      (G a (f a x) (g a y)).map fun (view', x', y') => ((view, view'), (x, x'), (y, y')) := fun hr => by
  obtain ⟨c, hA, hB, first⟩ := h hr
  obtain ⟨c', hA', hB', second⟩ := hG hr
  have rounds : PTime e fun a => c' * (r a + 1) := by ptime
  refine ⟨c' + c, hA.andThen rounds (hA'.adapt f fun _ z => z), hB.andThen rounds (hB'.adapt g fun _ z => z),
    fun a => ?_⟩
  rw [add_mul]
  exact (first a).andThen ((second a).adapt (G := fun x y => G a (f a x) (g a y)) IsProj.id fun _ _ => rfl)

/-- Alice draws a value in private. -/
theorem alice (h : Feasible e r F) (μ : ∀ a, X' a → Law (Z a))
    (hμ : PApprox (ext e X') fun p => μ p.1 p.2 := by ptime) (old : Bounded e X' := by ptime)
    (new : Bounded e Z := by ptime) :
    Feasible e r fun a x y => (F a x y).bind fun (view, x, y) => (μ a x).map fun z => (view, (x, z), y) :=
  have draws : Feasible e r _ := step μ (fun _ _ (_ : Empty) => false) (.const _) old new hμ (.const _)
  (h.call draws (fun _ x => x) fun _ _ => ()).finish (fun _ view => (view, fun _ => false)) (fun _ x => x)
    (fun _ (y, _) => y) fun _ _ _ => rfl

/-- Bob draws a value in private. -/
theorem bob (h : Feasible e r F) (μ : ∀ a, Y' a → Law (Z a))
    (hμ : PApprox (ext e Y') fun p => μ p.1 p.2 := by ptime) (old : Bounded e Y' := by ptime)
    (new : Bounded e Z := by ptime) :
    Feasible e r fun a x y => (F a x y).bind fun (view, x, y) => (μ a y).map fun z => (view, x, (y, z)) :=
  (h.swap.alice μ hμ old new).swap

/-- Alice sends a message, which Bob and Eve learn. -/
theorem aliceSends (h : Feasible e r F) (m : ∀ a, X' a → I a → Bool)
    (hm : PTime (ext e X') fun p => m p.1 p.2 := by ptime) (positions : Listed e I := by ptime) :
    Feasible e r fun a x y => (F a x y).map fun (view, x, y) => ((view, m a x), x, (y, m a x)) :=
  have sends : Feasible e r _ :=
    step (fun a (_ : I a → Bool) => .pure ()) (fun _ m => m) positions (by ptime) (.const _) (by ptime) .var
  (h.call sends m (fun _ _ => ()) hm).finish (fun _ view => view) (fun _ (x, _) => x) (fun _ y => y) fun _ _ _ => rfl

/-- Bob sends a message, which Alice and Eve learn. -/
theorem bobSends (h : Feasible e r F) (m : ∀ a, Y' a → I a → Bool)
    (hm : PTime (ext e Y') fun p => m p.1 p.2 := by ptime) (positions : Listed e I := by ptime) :
    Feasible e r fun a x y => (F a x y).map fun (view, x, y) => ((view, m a y), (x, m a y), y) :=
  (h.swap.aliceSends m hm positions).swap

end Feasible

end PlantedClique
