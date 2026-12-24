import Mathlib
import Shared.Complexity.Definitions.Bits
import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.PolyTime

/-!
# Explicit circuits of small depth

Circuits, their depth and the kinds of gates are the library's. A family of circuits is *explicit* if a Turing machine
writes down its `N`-th member in time polynomial in `N`.
-/

noncomputable section
namespace WeightedVote
open Complexity

/-- How a gate is written down: whether it is a majority or an AND, which of its arguments are negated, and whether its
result is negated. -/
abbrev GateName : Type := Bool × List Bool × Bool

/-- The gate with a given name. -/
def GateName.gate : GateName → Gate
  | (false, s, t) => (Gate.and s.length).negate s.get t
  | (true, s, t) => (Gate.majority s.length).negate s.get t

/-- How a wire is written down: as an input, a constant or the number of a gate. -/
def wireName {ι : Type} {s : ℕ} : Source ι s → ι ⊕ Bool ⊕ Fin s
  | .input i => .inl i
  | .const b => .inr (.inl b)
  | .gate j => .inr (.inr j)

/-- Given `N` in unary, a machine writes down in polynomial time every gate of `C N` with its arguments, and the output. -/
def Explicit {ι : ℕ → Type} [∀ N, Coded (ι N)] (C : ∀ N, Circuit (ι N) Unit) : Prop :=
  ∃ name : ∀ N, Fin (C N).size → GateName, (∀ N j, (C N).gate j = (name N j).gate) ∧
    PolyTime fun N => (fun j => (name N j, List.ofFn fun a => wireName ((C N).arg j a)), wireName ((C N).out ()))

variable {X : ℕ → Type} [∀ N, Bits (X N)] [∀ N, Coded (Idx (X N))]

/-- Explicit circuits with the given gates, size and depth compute `f N x` from the bits of `x`. -/
def HasExplicitCircuits (f : ∀ N, X N → F2) (gates : ℕ → GateSet) (size depth : ℕ → ℕ) : Prop :=
  ∃ C : ∀ N, Circuit (Idx (X N)) Unit, Explicit C ∧
    ∀ N, (C N).Over (gates N) ∧ (C N).size ≤ size N ∧ (C N).DepthAtMost (depth N) ∧
      ∀ x, (C N).eval (fun i => decide (bit i x = 1)) () = decide (f N x = 1)

/-- Explicit `NC¹`: polynomial size and logarithmic depth, with gates of at most two arguments. -/
def ExplicitNC1 (f : ∀ N, X N → F2) : Prop :=
  ∃ c : ℕ, HasExplicitCircuits f (fun _ => .binary) (fun N => (N + 2) ^ c) (fun N => c * (N.log2 + 1))

/-- Explicit `TC⁰`: polynomial size and constant depth, with majority gates of polynomially many arguments. -/
def ExplicitTC0 (f : ∀ N, X N → F2) : Prop :=
  ∃ c : ℕ, HasExplicitCircuits f (fun N => .majority ((N + 2) ^ c)) (fun N => (N + 2) ^ c) (fun _ => c)

/-- Explicit `AC⁰`: polynomial size and constant depth, with AND and OR gates of any number of arguments. -/
def ExplicitAC0 (f : ∀ N, X N → F2) : Prop :=
  ∃ c : ℕ, HasExplicitCircuits f (fun _ => .andOr) (fun N => (N + 2) ^ c) (fun _ => c)

end WeightedVote
