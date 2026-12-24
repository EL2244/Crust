import RangeAvoidance.BlackBox
import RangeAvoidance.SomeSolution
import RangeAvoidance.Smart
import RangeAvoidance.Oracles.Verifiers
import Shared.Complexity.Circuit.Bridge

/-!
# The statements about range avoidance ask for something, and their premises can be met
-/

noncomputable section

namespace RangeAvoidance

open Complexity Filter

/-- A solution has to look at the circuit: at every length, each string is in the range of some instance. -/
theorem exists_not_misses (N : ℕ) (y : List F2) : ∃ G : Netlist (Fin N) (Fin (N + 1)), ¬Misses G.run y :=
  ⟨⟨0, nofun, nofun, nofun, fun k => .inr (.inl (ofList (N + 1) y k))⟩, fun ⟨length, misses⟩ => misses 0 (ofFn_ofList length)⟩

/-- The conjunction of two inputs takes one gate, and no fewer. -/
theorem inSize_and : InSize .binary (fun x : Fin 2 → Bool => x 0 && x 1) 1 ∧
    ¬InSize .binary (fun x : Fin 2 → Bool => x 0 && x 1) 0 := by
  refine ⟨⟨⟨1, fun _ => ⟨2, fun v => v 0 && v 1⟩, fun _ a => .input a, fun _ => .gate 0, nofun⟩, fun _ => le_rfl, le_rfl,
    funext fun x => funext fun _ => by rw [Circuit.eval]; dsimp only; rw [Circuit.value]⟩, fun ⟨C, _, size, eval⟩ => ?_⟩
  have value (x) : C.eval x () = (x 0 && x 1) := congrFun (congrFun eval x) ()
  unfold Circuit.eval at value
  split at value
  · next i _ => exact absurd (value fun k => decide (k = i)) (by fin_cases i <;> decide)
  · exact absurd ((value fun _ => true).symm.trans (value fun _ => false)) (by decide)
  · next j _ => exact absurd (j.2.trans_le size) (Nat.not_lt_zero _)

/-- Every function has a circuit, within a factor `O(m ^ 2)` of the bound of Corollary 1.2. -/
theorem inSize_table {m : ℕ} (f : (Fin m → Bool) → Bool) : InSize .binary f (2 ^ m * (m + 2)) := by
  simpa using (HasCirc.table f).inSize

/-- One oracle gate computes the oracle. -/
theorem inOracleSize_oracle (A : Lang) (m : ℕ) : InOracleSize A (atLength A m) (m + 1) :=
  Smart.inOracleSize_of_stored [] (fun _ => rfl) (by simp)

/-- Probes and questions are counted. -/
theorem not_atMost {X Y : Type} (x : X) (V : Question X Y) (M : BlackBoxAlgorithm X Y) (q : ℕ) :
    ¬(BlackBoxAlgorithm.probe x fun _ => M).AtMost q 0 q ∧ ¬(BlackBoxAlgorithm.ask V fun _ => M).AtMost q q 0 :=
  ⟨fun h => h.1.false, fun h => h.1.false⟩

/-- With as many probes as points, no question is needed: the bound in `BorderlineNeeded` cannot be dropped. -/
theorem exists_smart_correct : ∃ M : BlackBoxAlgorithm (Str 0) (Str 1), M.AtMost 2 2 2 ∧
    ∀ G, ∃ y ∉ Set.range G, M.SmartlyOutputs G y := by
  refine ⟨.probe 0 fun y => .output (y + 1), ⟨two_pos, fun _ => trivial⟩, fun G => ⟨G 0 + 1, fun ⟨x, eq⟩ => ?_, rfl⟩⟩
  rw [Subsingleton.elim x 0] at eq
  simpa using congrFun eq 0

/-- There is an algorithm to which `NoSmartAlgorithm` applies. -/
theorem exists_correct_not_smart : ∃ c, ∀ᶠ N in atTop, ∃ M : BlackBoxAlgorithm (Str N) (Str (N + 1)),
    M.AtMost (poly c N) (poly c N) (poly c N) ∧ (∀ G y, M.MayOutput G y → y ∉ Set.range G) ∧
      ∃ G, ∀ y, ¬M.SmartlyOutputs G y := by
  obtain ⟨c, algorithm⟩ := black_box
  refine ⟨c, (no_smart_algorithm c).mono fun N h => ?_⟩
  obtain ⟨M, few, -, right⟩ := algorithm N
  have correct (G y) (may : M.MayOutput G y) : y ∉ Set.range G :=
    let ⟨_, missed, only⟩ := right G
    (only y).1 may ▸ missed
  exact ⟨M, few, correct, h M few correct⟩

/-- Proposition 7.1 with questions to the problem about circuits, and as many of them. -/
theorem some_solution_circuits :
    ∃ M : OracleAlgorithm (Σ N, Netlist (Fin N) (Fin (2 * N))) Verifier Bool (List F2), M.IsPolyTime ∧
      ∀ N G, 2 ≤ N → M.rounds ⟨N, G⟩ ≤ 6 * N ∧ ∀ O, circuitProblem.SolvedBy O → Misses G.run (M.run O ⟨N, G⟩) := by
  obtain ⟨Q, hQ, M, hM, right⟩ := some_solution
  obtain ⟨g, hg, yes, no⟩ := reducesTo_circuitProblem hQ
  refine ⟨translated M g, isPolyTime_translated hM hg, fun N G two => ⟨(right N G two).1, fun O hO => ?_⟩⟩
  rw [run_translated]
  exact (right N G two).2 _ ⟨fun x hx => hO.1 _ (yes x hx), fun x hx => hO.2 _ (no x hx)⟩

end RangeAvoidance
