import ShannonKEM.Definitions.QuantumPrograms
/-!
# What a program uses, and programs that are told about their queries

The proof builds new programs from the attacker, which watch her queries or run her backwards. They
learn which queries matter from *flags*: further bits that the oracles append to each answer.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical
variable {I : QuantumInterface} {W Q In Out : Type}

/-- Bounds on what a program uses. -/
structure Resources where
  /-- The classical cost. -/
  steps : ℝ
  /-- The part of it that is spent on classical queries. -/
  asked : ℝ
  /-- The gates and measurements, without the queries. -/
  plainGates : ℝ
  /-- The number of queries in superposition. -/
  queries : ℝ
  depth : ℝ

namespace Instruction

def askedCost : Instruction I W Q → ℕ
  | .classical (.ask k ..) => I.cost k
  | _ => 0

def plainGates : Instruction I W Q → ℕ
  | .gates layer _ => layer.length
  | .measure n .. => n
  | _ => 0

def queryCount : Instruction I W Q → ℕ
  | .queries n _ => n
  | _ => 0

end Instruction

structure QuantumProgram.Within (M : QuantumProgram I In Out) (r : Resources) : Prop where
  steps : (M.classicalCost : ℝ) ≤ r.steps
  asked : ((M.instructions.map Instruction.askedCost).sum : ℕ) ≤ r.asked
  plainGates : ((M.instructions.map Instruction.plainGates).sum : ℕ) ≤ r.plainGates
  queries : ((M.instructions.map Instruction.queryCount).sum : ℕ) ≤ r.queries
  depth : (M.depth : ℝ) ≤ r.depth

/-- Room for a few more gates and layers around each query, if a query has 194 layers. -/
def Resources.watched (r : Resources) : Resources :=
  { r with
    steps := 13 * (r.steps + 1)
    plainGates := r.plainGates + 32 * r.queries + 32
    depth := 21 / 20 * r.depth + 32 }

/-- Room for running a circuit forwards and then backwards. -/
def Resources.doubled (r : Resources) : Resources :=
  ⟨2 * r.steps, r.asked, 2 * r.plainGates, 2 * r.queries, 2 * r.depth⟩

/-- A set of queries, of all kinds. -/
abbrev Interface.QuerySet (I : Interface) : Type := ∀ k, Bits (I.Query k) → Prop

/-- Every answer has `n` more bits. -/
abbrev QuantumInterface.flagged (I : QuantumInterface) (n : ℕ) : QuantumInterface :=
  { I with Answer := fun k => I.Answer k ⊕ Fin n }

/-- Flag `i` says whether the query lies in the set `F i`. -/
def withFlags {n : ℕ} (O : I.Oracles) (F : Fin n → I.QuerySet) : (I.flagged n).Oracles :=
  fun k x => O k x ⧺ fun i => if F i k x then 1 else 0

end ShannonKEM.KEM
