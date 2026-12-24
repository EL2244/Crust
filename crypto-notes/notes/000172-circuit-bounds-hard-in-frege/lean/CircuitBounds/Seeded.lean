import CircuitBounds.Seeded.Descriptions
/-!
# From truth tables to seeded circuits (Section 9)

A refutation of Circuit_s(f) cannot skip any small circuit, so we may choose the circuit that the formula describes. The gate
of a seed bit reads one of the two constants, and which of them is left open.
-/
noncomputable section
namespace CircuitBounds
open ProofSystems
variable {V : Type} {n s : ℕ}

/-- The one property of Circuit_s(f) that the lower bounds use: it reduces to τ_f(U) for every seeded circuit that fits. -/
def IsEncoding (Φ : CNF V) (s : ℕ) (f : Input n → Bool) : Prop :=
  ∀ U : SeededCircuit n, U.size ≤ s → (Constraints.ofCNF Φ).ReducesTo (U.tau f)

namespace SeededCircuit
variable (U : SeededCircuit n) (f : Input n → Bool) (fits : U.size ≤ s)

/-- The node of `U` that a gate of the formula stands for. The spare gates repeat the output gate. -/
def nodeAt (g : Fin s) : Fin U.size := ⟨min g U.output, lt_of_le_of_lt (min_le_right _ _) U.output.isLt⟩

def embedNode : Node n U.size → Node n s
  | .const b => .const b
  | .input j => .input j
  | .gate a => .gate (a.castLE fits)

open Classical in
/-- The circuit and the values that an assignment to the variables of τ_f(U) stands for. -/
def describe (y : U.Var → Bool) : Description n s where
  type g := if U.IsSeed (U.nodeAt g) then .or else U.circuit.type (U.nodeAt g)
  arg g i := if U.IsSeed (U.nodeAt g) then .const (U.value f y (fun _ => false) (U.nodeAt g))
    else U.embedNode fits (U.circuit.arg (U.nodeAt g) i)
  val α g := U.value f y α (U.nodeAt g)
  acyclic g i a h := by
    split at h
    · cases h
    · cases e : U.circuit.arg (U.nodeAt g) i <;> rw [e] at h <;> cases h
      have earlier := Fin.lt_def.1 (U.circuit.acyclic _ i _ e)
      exact earlier.trans_le (min_le_left g.val U.output.val)

open Classical in
theorem describe_arg_value (y : U.Var → Bool) (α : Input n) (g : Fin s) (i : Fin 2) :
    ((U.describe f fits y).arg g i).value α ((U.describe f fits y).val α) =
      Node.value α (U.value f y α) (if U.IsSeed (U.nodeAt g) then .gate (U.nodeAt g) else U.circuit.arg (U.nodeAt g) i) := by
  by_cases seed : U.IsSeed (U.nodeAt g) <;> simp only [describe, seed, ite_true, ite_false]
  · exact U.value_seed f seed y _ _
  · rcases U.circuit.arg (U.nodeAt g) i with _ | _ | a
    · rfl
    · rfl
    · have := U.output_last
      exact congrArg (U.value f y α) (Fin.ext (min_eq_left (show a.val ≤ _ by omega)))

/-- The shape of a gate depends on at most one seed bit. -/
theorem describe_shape_isAtomic (g : Fin s) (i : Fin 2) (φ : Node n s → Bool) :
    IsAtomic fun y => φ ((U.describe f fits y).arg g i) := by
  classical
  exact (U.value_isAtomic f (fun _ => false) (U.nodeAt g)).comp fun b =>
    φ (if U.IsSeed (U.nodeAt g) then .const b else U.embedNode fits (U.circuit.arg (U.nodeAt g) i))

theorem describe_isAtomic (z : CircuitBounds.Var n s) : IsAtomic fun y => (U.describe f fits y).assignment z := by
  cases z with
  | type g op => exact .const ((U.describe f fits fun _ => false).assignment (.type g op))
  | wire g i a => exact U.describe_shape_isAtomic f fits g i (· = a)
  | arg α g i => exact (U.nodeValue_isAtomic f α _).congr fun y => (U.describe_arg_value f fits y α g i).symm
  | val α g => exact U.value_isAtomic f α _

/-- A gate of the formula is right on `α` if the corresponding constraint of τ_f(U) holds. -/
theorem describe_right (α : Input n) (g : Fin s) : (U.tau f).OneImplies fun y => (U.describe f fits y).RightAt f α g := by
  refine (U.oneImplies_constraint f α (U.nodeAt g)).mono fun y constraint => ⟨?_, fun last => ?_⟩
  · rw [Circuit.CorrectAt, describe_arg_value, describe_arg_value]
    by_cases seed : U.IsSeed (U.nodeAt g)
    · simp [describe, seed]
    · simp only [describe, seed, ite_false]
      exact constraint seed
  · have := U.output_last
    exact ite_eq_left (Fin.ext (min_eq_right (by omega)))

/-- An encoding may use any variables that are atoms for these circuits, if each clause concerns one gate on one input. -/
theorem reduces_of_local {Φ : CNF V} (meaning : Description n s → V → Bool)
    (atomic : ∀ z, IsAtomic fun y => meaning (U.describe f fits y) z)
    (isLocal : ∀ C ∈ Φ, ∃ α g, ∀ K : Description n s, K.RightAt f α g → Clause.Holds C (meaning K)) :
    (Constraints.ofCNF Φ).ReducesTo (U.tau f) := by
  obtain ⟨ρ, values⟩ := exists_projection (σ := fun y => meaning (U.describe f fits y)) atomic
  refine ⟨ρ, ?_⟩
  rintro _ ⟨C, mem, rfl⟩
  obtain ⟨α, g, holds⟩ := isLocal C mem
  rw [values]
  exact (U.describe_right f fits α g).mono fun _ => holds _

end SeededCircuit

/-- **Lemma 9.4.** Circuit_s(f) reduces to τ_f(U) for every seeded circuit `U` of size at most `s`. -/
theorem circuitFormula_isEncoding (s : ℕ) (f : Input n → Bool) : IsEncoding (circuitFormula s f) s f := fun U fits =>
  U.reduces_of_local f fits Description.assignment (U.describe_isAtomic f fits) fun _ => circuitFormula_local

/-- **Remark 9.5.** So does the 4-CNF. -/
theorem splitFormula_isEncoding (s : ℕ) (f : Input n → Bool) : IsEncoding (splitFormula s f) s f := fun U fits => by
  refine U.reduces_of_local f fits Description.splitAssignment ?_ fun _ => splitFormula_local
  rintro (z | ⟨g, i, j⟩)
  · exact U.describe_isAtomic f fits z
  · exact U.describe_shape_isAtomic f fits g i (· ∈ (nodesBefore n g).take j)

end CircuitBounds
