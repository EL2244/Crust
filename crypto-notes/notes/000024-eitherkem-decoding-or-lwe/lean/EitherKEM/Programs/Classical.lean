import EitherKEM.Programs.Staging
/-!
# A classical attacker is a quantum attacker without gates

The two kinds of program translate into each other. This file also relates the counts of `usage` to the costs.
-/
noncomputable section
namespace EitherKEM
open Classical ShannonKEM.KEM Shared.Quantum
variable {I : QuantumInterface} {P : Params} {CT V In Out W Q : Type} {h d : ℕ}

theorem exists_quantum_of_classical (E : ClassicalProgram I.toInterface In Out) : ∃ M : QuantumProgram I In Out,
    M.classicalCost = E.cost ∧ M.gates = 0 ∧ M.depth = 0 ∧ ∀ O x y, M.prob O x y = if E.run O x = y then 1 else 0 := by
  refine ⟨{ Wire := E.Wire, Qubit := Unit, instructions := E.steps.map .classical, output := E.output },
    congrArg List.sum List.map_map, count_quantum (fun _ => rfl) _, ?_, fun O x y => ?_⟩
  · exact Nat.le_zero.1 ((longestPhase_le_sum 0).trans_eq ((Nat.zero_add _).trans (count_quantum (fun _ => rfl) _)))
  · have run := mean_steps (Q := Unit) O (fun s => if s.wires ∘ E.output = y then 1 else 0) E.steps [] (.start x)
      zeroState
    rwa [List.append_nil, mean_nil, normSq_zeroState, one_mul] at run

/-- Without gates, only the classical steps matter. -/
theorem exists_steps_of_no_gates [Fintype Q] [DecidableEq Q] (l : List (Instruction I W Q))
    (noGates : (l.map Instruction.gateCount).sum = 0) :
    ∃ steps : Steps I W, (steps.map Step.cost).sum ≤ (l.map Instruction.classicalCost).sum ∧
      ∀ O f s ψ, mean O f l s ψ = normSq ψ * f (runSteps O steps s) := by
  induction l with
  | nil => exact ⟨[], le_rfl, fun _ _ _ _ => rfl⟩
  | cons i l later =>
    rw [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at noGates
    obtain ⟨steps, cost, run⟩ := later noGates.2
    cases i
    case classical step => exact ⟨step :: steps, Nat.add_le_add_left cost _, fun _ _ _ _ => run ..⟩
    all_goals refine ⟨steps, cost.trans (Nat.le_add_left _ _), fun O f s ψ => ?_⟩
    case gates => rw [mean_gates, run, (actsUnitarily_applyGates _ _).normSq_eq]
    case queries => rw [mean_queries, run, (actsUnitarily_applyQueries _ _).normSq_eq]
    case rename => rw [mean_rename, run, (actsUnitarily_applyRename _ _ _).normSq_eq]
    case restart => rw [mean_restart, run, normSq_zeroState, one_mul]
    case measure n qubits outcomes =>
      obtain rfl : n = 0 := noGates.1
      have same (x) : s.write outcomes x = s := congrArg (State.mk · _) (Function.extend_of_isEmpty ..)
      simp only [mean_measure, run, same, ← Finset.sum_mul, sum_normSq_collapse]

theorem exists_classical_of_quantum (M : QuantumProgram I In Out) (noGates : M.gates = 0) :
    ∃ E : ClassicalProgram I.toInterface In Out,
      E.cost ≤ M.classicalCost ∧ ∀ O x y, M.prob O x y = if E.run O x = y then 1 else 0 := by
  obtain ⟨steps, cost, run⟩ := exists_steps_of_no_gates M.instructions noGates
  exact ⟨⟨M.Wire, steps, M.output⟩, cost, fun O x y => by rw [QuantumProgram.prob, run, normSq_zeroState, one_mul]; rfl⟩

theorem classicalCost_steps {l : Steps I W} {n : ℕ} (cost : stepsCost l ≤ .gates n) :
    ((l.map (.classical (Q := Q))).map Instruction.classicalCost).sum ≤ n := by
  suffices (stepsCost l).hashes + (stepsCost l).decaps = 0 → _ = (stepsCost l).steps from
    Eq.trans_le (this (by simp at cost; omega)) cost.1
  clear cost
  induction l with
  | nil => exact fun _ => rfl
  | cons step l rest =>
    rw [List.map_cons, List.map_cons, List.sum_cons]
    cases step
    case ask k _ _ => by_cases hash : k = I.hash <;> simp [stepsCost, Cost.query, hash]
    all_goals exact fun none => congrArg (_ + ·) (rest (by simpa [stepsCost] using none))

theorem classicalCost_eq (E : QuantumProgram (queries P CT V h d) In Out) :
    E.classicalCost = (usage E).steps + h * (usage E).N + d * (usage E).Nd := by
  simp only [usage, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rcases i with (_ | _ | _ | ⟨_ | _, _, _⟩) | _ | _ | _ | _ | _ <;>
    simp [Count.steps, Count.hashes, Count.decapsulations, Instruction.classicalCost, Step.cost]

/-- If no phase has a round of queries in superposition, then there are no such queries. -/
theorem no_rounds {l : List (Instruction I W Q)} {n : ℕ}
    (none : longestPhase (fun i => min 1 (Count.superpositions i)) n l = 0) :
    n = 0 ∧ (l.map Count.superpositions).sum = 0 := by
  induction l generalizing n with
  | nil => exact ⟨none, rfl⟩
  | cons i l later =>
    rw [List.map_cons, List.sum_cons]
    by_cases ends : i = .restart
    · subst ends
      obtain ⟨first, rest⟩ := Nat.max_eq_zero_iff.1 none
      exact ⟨first, (Nat.zero_add _).trans (later rest).2⟩
    · have := later ((longestPhase_cons ends n).symm.trans none)
      omega

/-- The gates and the depth bound the queries in superposition and their rounds. -/
theorem usage_bounds (E : QuantumProgram (queries P CT V h d) In Out) :
    h * (usage E).Q ≤ (usage E).g ∧ (usage E).Δ ≤ (usage E).Q ∧ 194 * (usage E).Δ ≤ (usage E).D ∧
      (usage E).Q ≤ (usage E).Δ * (usage E).Q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [usage, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun i _ => ?_
    cases i <;> simp [Count.superpositions, Instruction.gateCount, Nat.mul_comm]
  · exact (longestPhase_le_sum 0).trans ((Nat.zero_add _).trans_le (List.sum_le_sum fun _ _ => min_le_right _ _))
  · have deep := longestPhase_flatMap_le (l := E.instructions) (T := fun i => [i]) (w := Instruction.layers)
      (w' := fun i => min 1 (Count.superpositions i)) (a := 194) (b := 1) (d := 0) (d' := 0) rfl
      (fun i _ other => ⟨by simpa using other.symm, by
        cases i <;> simp [Count.superpositions, Instruction.layers] <;> omega⟩) le_rfl
    rwa [List.flatMap_singleton', one_mul] at deep
  · obtain none | some := Nat.eq_zero_or_pos (usage E).Δ
    exacts [(no_rounds none).2.trans_le (Nat.zero_le _), Nat.le_mul_of_pos_left _ some]

end EitherKEM
