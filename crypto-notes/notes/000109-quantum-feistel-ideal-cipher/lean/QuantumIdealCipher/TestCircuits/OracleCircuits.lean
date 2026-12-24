import QuantumIdealCipher.TestCircuits.Sketches
import QuantumIdealCipher.Oracles.Entries

/-! # Test circuits with queries

The queries go through one fixed port. In a quantum execution the oracle is a function on bit strings. In a symbolic
execution it is a function on formal sums, and the entries that a compressed oracle would hold count among the words
known outside. -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum

/-- The control data of a query: its direction and its tag. -/
abbrev Shape.Request (σ : Shape) : Type := Bool × σ.Tag

/-- The word registers of a query: its arguments, and the registers that receive the answer. -/
abbrev Shape.Port (σ : Shape) : Type := σ.Arg ⊕ Fin σ.width

/-- A list of steps and queries (`none`). The steps act on the port and on the circuit's own registers `C` and `W`. -/
abbrev OracleCircuit (σ : Shape) (C W : Type) [Fintype W] [DecidableEq W] : Type :=
  List (Option (Step (σ.Request × C) (σ.Port ⊕ W)))

variable {σ : Shape} {C W V E : Type}

/-- One query: the answer at the point in the port is added to the response registers. -/
def Oracle.ask [Add V] (O : Oracle σ V) (s : (σ.Request × C) × (σ.Port ⊕ W → V)) : (σ.Request × C) × (σ.Port ⊕ W → V) :=
  (s.1, Sum.elim (Sum.elim (fun i => s.2 (.inl (.inl i)))
    fun l => s.2 (.inl (.inr l)) + O.answer ⟨s.1.1.1, s.1.1.2, fun i => s.2 (.inl (.inl i))⟩ l) fun i => s.2 (.inr i))

/-- The span of the words of a sketch that have names. -/
def namedSpan [AddCommGroup V] [Module F2 V] (x : W → Option V) : Submodule F2 V := .span F2 {v | ∃ i, x i = some v}

/-- The sketch with the point `z` and the response `y` in the port, and `s` in the other registers. -/
def Sketch.atPort (z : Point σ V) (y : Fin σ.width → V) (s : Sketch C W V) : Sketch (σ.Request × C) (σ.Port ⊕ W) V :=
  (((z.back, z.tag), s.1), Sum.elim (fun i => some (Sum.elim z.word y i)) s.2)

variable [Fintype W] [DecidableEq W]

namespace OracleCircuit

/-- The number of queries. -/
def queries (T : OracleCircuit σ C W) : ℕ := T.countP Option.isNone

/-- The circuit without its queries. -/
def steps (T : OracleCircuit σ C W) : TestCircuit (σ.Request × C) (σ.Port ⊕ W) := T.filterMap id

/-- Quantum execution with the oracle `O`. -/
def op [Fintype C] [DecidableEq C] {n : ℕ} (O : Oracle σ (Word n)) :
    OracleCircuit σ C W → Op ((σ.Request × C) × (σ.Port ⊕ W → Word n))
  | [] => 1
  | some S :: rest => op O rest * S.op n
  | none :: rest => op O rest * basisMap O.ask

/-- Symbolic execution with the oracle `O`. Between two queries, the entries that the oracle holds do not change. -/
inductive Moves [AddCommGroup V] [Module F2 V] (O : Oracle σ V) (K : Submodule F2 V) :
    OracleCircuit σ C W → (s t : Sketch (σ.Request × C) (σ.Port ⊕ W) V) → Prop
  | steps {T : TestCircuit (σ.Request × C) (σ.Port ⊕ W)} {s t : Sketch (σ.Request × C) (σ.Port ⊕ W) V}
      (moves : T.Moves (K ⊔ spanOf (O.held (K ⊔ namedSpan s.2))) s t)
      (held : O.held (K ⊔ namedSpan t.2) = O.held (K ⊔ namedSpan s.2)) : Moves O K (T.map some) s t
  | query (z : Point σ V) (y : Fin σ.width → V) (s : Sketch C W V) :
      Moves O K [none] (.atPort z y s) (.atPort z (y + O.answer z) s)
  | append {T T' s m t} : Moves O K T s m → Moves O K T' m t → Moves O K (T ++ T') s t

end OracleCircuit

/-- Circuits whose steps depend on read-only control data in `E`, while the times of their queries do not. -/
abbrev CircuitFamily (σ : Shape) (C W E : Type) [Fintype W] [DecidableEq W] : Type :=
  List (Option (E → Step (σ.Request × C) (σ.Port ⊕ W)))

/-- The circuit for one value of the data. -/
def CircuitFamily.given (T : CircuitFamily σ C W E) (e : E) : OracleCircuit σ C W := T.map (Option.map (· e))

/-- The number of queries, which is the same for all values of the data. -/
def CircuitFamily.queries (T : CircuitFamily σ C W E) : ℕ := T.countP Option.isNone

@[simp] theorem CircuitFamily.queries_given (T : CircuitFamily σ C W E) (e : E) : (T.given e).queries = T.queries := by
  simp [given, queries, OracleCircuit.queries, Function.comp_def]

end QuantumIdealCipher
