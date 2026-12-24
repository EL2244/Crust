import Mathlib
import Shared.Complexity.Definitions.CircuitClasses
import Shared.Complexity.Definitions.Bits
import Shared.Probability.Definitions

/-!
# Protocols as circuits (Section 6)

Circuits and the classes `NC k` are those of the shared library, and everything is non-uniform. A bit is an element of
`F2 = ZMod 2`, and `law X` is the distribution of `X r` for uniform `r`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real

/-- Strings of `n` bits. Addition is XOR. -/
abbrev Str (n : ℕ) : Type := Fin n → F2

/-! ## Circuits -/

section
variable {ι κ : Type}

/-- The outputs of a circuit, with bits written as elements of `F₂`. -/
def run (C : Circuit ι κ) (x : ι → F2) (k : κ) : F2 := if C.eval (fun i => x i = 1) k then 1 else 0

/-- `f` has a circuit of at most the given size and depth. Both inputs and gates count toward the size. Unless other
gates are named, a gate is any function of two bits. A real bound on the depth is rounded down. -/
def HasCircuit [Fintype ι] (f : (ι → F2) → F2) (size : ℕ) (depth : ℝ) (gates : GateSet := .binary) : Prop :=
  ∃ C : Circuit ι Unit,
    C.Over gates ∧ Fintype.card ι + C.size ≤ size ∧ C.DepthAtMost ⌊depth⌋₊ ∧ ∀ x, run C x () = f x

/-- `f` has a circuit of at most the given depth, of any size. -/
def HasCircuitOfDepth [Fintype ι] (f : (ι → F2) → F2) (depth : ℝ) : Prop := ∃ size, HasCircuit f size depth

end

/-- The assumption `NC ≠ NC¹`, for languages. By `JustTooDeep` it is the same for the paper's families of functions. -/
def Separation : Prop := (⋃ k, NC k) ≠ NC 1

/-! ## Protocols -/

inductive Party
  | alice
  | bob
  deriving DecidableEq

/-- A protocol is the circuit of its whole execution. The execution consists of turns, in each of which one party acts.
Every wire belongs to a turn. The message of a turn consists of those of its wires that are in the transcript. -/
structure Protocol where
  coins : ℕ
  /-- The number of bits in the transcript. -/
  length : ℕ
  /-- A bound on the number of turns in which anything is sent. -/
  messages : ℕ
  /-- The inputs are the coins of both parties. The outputs are the transcript, and one bit for each party. -/
  circuit : Circuit (Fin coins) (Fin length ⊕ Party)
  binary : circuit.Over .binary
  /-- The turn to which a wire belongs. -/
  turn : Source (Fin coins) circuit.size → ℕ
  /-- The party that acts in a turn. -/
  party : ℕ → Party
  /-- A gate reads nothing from a later turn. -/
  reads_past : ∀ j a, turn (circuit.arg j a) ≤ turn (.gate j)
  /-- Every wire that a gate reads belongs to the same party as the gate, or is in the transcript. -/
  reads_known : ∀ j a,
    party (turn (circuit.arg j a)) = party (turn (.gate j)) ∨ ∃ i, circuit.arg j a = circuit.out (.inl i)
  /-- Only the first `messages` turns have a message. -/
  turn_lt : ∀ i, turn (circuit.out (.inl i)) < messages
  /-- The output of a party is one of its own wires. -/
  own_output : ∀ p, party (turn (circuit.out (.inr p))) = p

namespace Protocol

variable (P : Protocol)

/-- The size counts coins, gates and the bits that are sent. -/
def size : ℕ := P.coins + P.circuit.size + P.length

/-- The wires are the coins, the gates and the two constants. -/
abbrev Wire : Type := Source (Fin P.coins) P.circuit.size

abbrev owner (w : P.Wire) : Party := P.party (P.turn w)

/-- The wire that carries a bit of the transcript. -/
abbrev sent (i : Fin P.length) : P.Wire := P.circuit.out (.inl i)

/-- A schedule says at what time each wire is ready. -/
structure IsSchedule (time : P.Wire → ℕ) : Prop where
  /-- A gate takes one step, once its arguments are ready. -/
  gate : ∀ j, 0 < time (.gate j) ∧ ∀ a, time (P.circuit.arg j a) < time (.gate j)
  /-- The messages are sent whole and in order. Nobody gets a head start from part of a message. All bits of a
  message thus have the same time, and a wire that is needed sooner is copied before it is sent. -/
  whole : ∀ i i', P.turn (P.sent i) ≤ P.turn (P.sent i') → time (P.sent i) ≤ time (P.sent i')

/-- The execution takes at most the given parallel time, from beginning to end. This bounds the depth of its circuit,
which is all that the paper asks. -/
def DepthAtMost (depth : ℝ) : Prop := ∃ time, P.IsSchedule time ∧ ∀ w, time w ≤ depth

def transcript (r : Str P.coins) : Str P.length := fun i => run P.circuit r (.inl i)

def output (p : Party) (r : Str P.coins) : F2 := run P.circuit r (.inr p)

/-- The probability that the two outputs differ. -/
def error : ℝ := (unif (Str P.coins)).pr fun r => P.output .alice r ≠ P.output .bob r

/-- The joint distribution of the transcript and the key, which is Alice's output. -/
def session : Law (Str P.length × F2) := law fun r => (P.transcript r, P.output .alice r)

end Protocol

/-! ## Eavesdroppers -/

/-- A string and a key are drawn from `μ`. The advantage of `E` is its chance of guessing the key from the string,
less `1/2`. An eavesdropper gains nothing from coins, since she can fix the best ones, nor from being wrong more often
than right, since she can negate her guess. -/
def advantage {T : Type} (μ : Law (T × F2)) (E : T → F2) : ℝ := (μ.pr fun s => E s.1 = s.2) - 1 / 2

/-- At the sizes in `I`, the key is hidden from every eavesdropper of logarithmic depth, however large her constant. -/
def HiddenFromNC1 {ℓ : ℕ → ℕ} (μ : ∀ n, Law (Str (ℓ n) × F2)) (I : Set ℕ) : Prop :=
  ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ I → ∀ E, HasCircuitOfDepth E (K * logb 2 n) → advantage (μ n) E < 1 / n ^ K

end LogDepthKeys
