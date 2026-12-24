import ConstantNoise.Definitions.Game
import ConstantNoise.Simulation.Traces

/-! # A program of cost T makes at most T / 153,600 hash queries, and these are of bounded length -/

noncomputable section
namespace ConstantNoise

def Query.IsHash (q : Query) : Prop := ∃ f x j, q = .hash f x j

/-- The attacker makes at most `Q` hash queries and `qD` decapsulation queries. -/
structure Attacker.QueriesAtMost {U : ℕ} (A : Attacker U) (Q qD : ℕ) : Prop where
  hashes : ∀ pk, (A pk).AsksAtMost Query.IsHash Q
  decaps : ∀ pk, (A pk).AsksAtMost (fun q => ∃ ν ct, q = .decaps ν ct) qD

/-- The query stays within the part of the oracle that is cut off at the length `B`. -/
def Query.Fits (B : ℕ) : Query → Prop
  | .hash _ x j => x.length < B ∧ (j + 1) * 1344 ≤ B
  | _ => True

variable {program : List (Instruction QueryName)} {M T : ℕ} {stack : List ℕ} {m : Memory} {A : Strategy Query}

theorem Runs.hashes (h : Runs gameOracles program M stack m T A) : A.AsksAtMost Query.IsHash (T / 153600) := by
  induction h with
  | halt => trivial
  | @step line stack m T i next _ _ _ ih =>
    have same (x) := (ih x).weaken (Nat.div_le_div_right (Nat.le_add_left T (i.cost gameOracles)))
    cases i with
    | draw => exact fun x => same _
    | query name =>
      rw [Instruction.behaviour, Strategy.AsksAtMost]
      cases name with
      | hash f l d =>
        have cost : 153600 ≤ Instruction.cost gameOracles (.query (.hash f l d)) := Nat.le_max_left _ _
        rw [ite_eq_left ⟨_, _, _, rfl⟩]
        exact ⟨by omega, fun x => (ih x).weaken (by omega)⟩
      | _ => rw [ite_eq_right (by simp [gameOracles, Query.IsHash])]; exact same
    | _ => exact same 0

/-- A query pays for its input and for the digits of its block number. So the block number is below 2^T. -/
theorem Runs.fits (h : Runs gameOracles program M stack m T A) {B : ℕ} (large : 2 ^ T * 2688 ≤ B) :
    A.AsksOnly (Query.Fits B) := by
  induction h with
  | halt => trivial
  | @step line stack m T i next _ _ _ ih =>
    have below {a : ℕ} (le : a ≤ i.cost gameOracles + T) : 2 ^ a * 2688 ≤ B :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) le)).trans large
    have rest (x) := ih x (below (Nat.le_add_left _ _))
    cases i with
    | draw => exact fun x => rest _
    | query name =>
      refine ⟨?_, rest⟩
      cases name with
      | hash f l d =>
        have cost : 4 * (l + d + 1) ≤ Instruction.cost gameOracles (.query (.hash f l d)) := Nat.le_max_right _ _
        have input (a b : ℕ) (lt : a < b) : a < b * 2688 := by clear * - lt; omega
        have index (a b : ℕ) (lt : a < b) : (b + a + 1) * 1344 ≤ b * 2688 := by clear * - lt; linarith
        exact ⟨by rw [List.length_ofFn]; exact (input _ _ Nat.lt_two_pow_self).trans_le (below (by omega)),
          (index _ _ (Complexity.num_lt _)).trans (below (by omega))⟩
      | _ => trivial
    | _ => exact rest 0

variable {U qD N : ℕ}

theorem Attacker.Within.queriesAtMost {A : Attacker U} (h : A.Within T qD N) : A.QueriesAtMost (T / 153600) qD := by
  obtain ⟨memory, program, time, cost, runs⟩ := h.program
  have le : time ≤ T := (Nat.le_add_left _ _).trans (Nat.cast_le.1 cost)
  exact ⟨fun pk => (runs pk).hashes.weaken (Nat.div_le_div_right le), h.decaps⟩

/-- The attacker does not notice that the oracle is cut off, if it is cut off late enough. -/
theorem Attacker.Within.exists_cutOff {A : Attacker U} (h : A.Within T qD N) :
    ∃ B₀, ∀ B ≥ B₀, ∀ pk, (A pk).AsksOnly (Query.Fits B) := by
  obtain ⟨memory, program, time, -, runs⟩ := h.program
  exact ⟨_, fun B large pk => (runs pk).fits large⟩

end ConstantNoise
