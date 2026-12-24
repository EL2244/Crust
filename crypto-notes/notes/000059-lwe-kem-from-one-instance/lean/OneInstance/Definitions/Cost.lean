import Shared.Cryptography.Definitions.Attackers

/-!
# Programs, black boxes and their costs

Costs are counted in gates. A randomised algorithm is a function `X → Law Y`, which gives the distribution of the output
on each input. Inputs and outputs are presented as bits; a residue modulo 8191 is written in binary, with 13 bits.
As in `HasCirc`, a wire is described by its value, which is a function of the input.
-/

noncomputable section
namespace OneInstance
open Complexity

variable {X Y Q R : Type}

/-! ## Programs: gates and memory accesses -/

/-- The contents of any number of memories. The number of a memory and an address give a word. -/
abbrev Memories := ℕ × List F2 → List F2

/-- A program part of the way through: the wires that it has computed, and its memories on each input. -/
structure State (X : Type) where
  wires : Set (X → F2)
  memories : X → Memories

/-- At the start, the wires are the input bits and the two constants, and the memories are empty. -/
def State.start (X : Type) [Bits X] : State X := ⟨inputs X, fun _ _ => []⟩

/-- Every bit of `f` is on a wire. -/
def State.Holds [Bits Y] (s : State X) (f : X → Y) : Prop := ∀ j, (fun x => bit j (f x)) ∈ s.wires

/-- `Step s c t`: one instruction of cost `c` leads from `s` to `t`. A gate with two inputs costs 1. An access to the memory
`m` costs one more than the total length of its address and its word. Bits that were never stored are read as 0. -/
inductive Step (s : State X) : ℕ → State X → Prop
  | gate (op : F2 → F2 → F2) {a b : X → F2} : a ∈ s.wires → b ∈ s.wires →
      Step s 1 { s with wires := insert (fun x => op (a x) (b x)) s.wires }
  | store (m : ℕ) (address word : List (X → F2)) : (∀ w ∈ address ++ word, w ∈ s.wires) →
      Step s (1 + address.length + word.length)
        { s with memories := fun x => Function.update (s.memories x) (m, address.map (· x)) (word.map (· x)) }
  | load (m : ℕ) (address : List (X → F2)) (width : ℕ) : (∀ w ∈ address, w ∈ s.wires) →
      Step s (1 + address.length + width)
        { s with wires := s.wires ∪ Set.range fun (i : Fin width) x => (s.memories x (m, address.map (· x))).getD i 0 }

/-- From the state `s`, a fixed sequence of instructions of total cost at most `c` puts `f` on the wires. -/
inductive Reaches [Bits Y] (f : X → Y) : State X → ℕ → Prop
  | stop {s c} : s.Holds f → Reaches f s c
  | step {s t c d} : Step s c t → Reaches f t d → Reaches f s (c + d)

/-- A program of cost at most `c` computes `f`. -/
def HasProgram [Bits X] [Bits Y] (f : X → Y) (c : ℕ) : Prop := Reaches f (.start X) c

/-! ## Classes of algorithms -/

/-- A class of algorithms says which randomised functions can be computed within each cost. -/
structure Algorithms : Type 1 where
  Computes : ∀ {X Y : Type} [Bits X] [Bits Y], (X → Law Y) → ℕ → Prop

/-- The paper's class: distributions on programs of cost at most `c`. -/
def programs : Algorithms where
  Computes {X Y} _ _ f c := ∃ μ : Law (X → Y), (∀ g ∈ μ.support, HasProgram g c) ∧ ∀ x, f x = μ.map (· x)

/-! ## Using an algorithm as a black box -/

/-- `BlackBox F runs gates`: there is one randomised Boolean circuit, with at most `gates` gates, that computes `F A` with
at most `runs` runs of `A`, whatever the algorithm `A` is. Each run is made from the start, with independent randomness.

The circuit either computes its output, or computes a query and a state and goes on from the answer and the state, or
makes a random choice that does not depend on its input. (The state may have any type, since only its bits are computed
and read.) -/
inductive BlackBox [Bits Q] [Bits R] [Bits Y] :
    ∀ {X : Type} [Bits X], ((Q → Law R) → X → Law Y) → (runs gates : ℕ) → Prop
  | output {X : Type} [Bits X] {f : X → Y} {r s} : HasCirc f s → BlackBox (fun _ x => .pure (f x)) r s
  | run {X S} [Bits X] [Bits S] {g : X → Q × S} {F : (Q → Law R) → R × S → Law Y} {r s t} :
      HasCirc g s → BlackBox F r t → BlackBox (fun A x => (A (g x).1).bind fun a => F A (a, (g x).2)) (r + 1) (s + t)
  | draw {X Ω : Type} [Bits X] (μ : Law Ω) {F : Ω → (Q → Law R) → X → Law Y} {r s} :
      (∀ ω, BlackBox (F ω) r s) → BlackBox (fun A x => μ.bind fun ω => F ω A x) r s

/-- The class can run its algorithms one after another inside such a circuit, with costs that add. The circuit's constants
and random choices are free, so such a class is non-uniform and contains the distributions on its algorithms. -/
def Algorithms.CostsAdd (𝒜 : Algorithms) : Prop :=
  ∀ {Q R X Y : Type} [Bits Q] [Bits R] [Bits X] [Bits Y] {F : (Q → Law R) → X → Law Y} {A : Q → Law R} {runs gates T : ℕ},
    BlackBox F runs gates → 𝒜.Computes A T → 𝒜.Computes (F A) (runs * T + gates)

end OneInstance
