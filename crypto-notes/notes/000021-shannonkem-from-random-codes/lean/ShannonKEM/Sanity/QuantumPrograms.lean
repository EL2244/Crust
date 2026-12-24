import ShannonKEM.Quantum.Programs.Basic
import ShannonKEM.Statements.Sanity
import Shared.Probability.Basic
/-!
# Tests of the definition of quantum programs
-/
noncomputable section
namespace ShannonKEM.KEM.Sanity
open Shared.Quantum

theorem quantum_programs_are_normalized : QuantumProgramsAreNormalized :=
  fun _ _ _ M O x => ⟨M.prob_nonneg O x, M.sum_prob O x⟩

theorem quantum_hardness_implies_classical : QuantumHardnessImpliesClassical := by
  intro p Ξ W maxDepth product nonneg hard M cheap
  have translate (steps : List (Step noQueries (p.Instance ⊕ M.Wire))) :
      ∃ l : List (Instruction solverQueries (p.Instance ⊕ M.Wire) Unit),
        longestPhase Instruction.layers 0 l = 0 ∧ (l.map Instruction.gateCount).sum = 0 ∧
        (l.map Instruction.classicalCost).sum = (steps.map Step.cost).sum ∧
        ∀ O f s, mean O f l s zeroState = f (steps.foldl (Step.run fun _ => id) s) := by
    induction steps with
    | nil => exact ⟨[], rfl, rfl, rfl, fun O f s => by rw [mean, normSq_zeroState, one_mul]; rfl⟩
    | cons step steps ih =>
      obtain ⟨l, depth, gates, cost, run⟩ := ih
      obtain ⟨same, sameCost, sameRun⟩ : ∃ same : Step solverQueries.toInterface _,
          same.cost = step.cost ∧ ∀ O s, same.run O s = step.run (fun _ => id) s := by
        cases step with
        | gate op a b result => exact ⟨.gate op a b result, rfl, fun _ _ => rfl⟩
        | load memory address word => exact ⟨.load memory address word, rfl, fun _ _ => rfl⟩
        | store memory address word => exact ⟨.store memory address word, rfl, fun _ _ => rfl⟩
        | ask k => exact k.elim
      exact ⟨.classical same :: l, depth, (Nat.zero_add _).trans gates,
        congrArg₂ (· + ·) sameCost cost, fun O f s => by rw [mean, run, sameRun]; rfl⟩
  obtain ⟨l, depth, gates, cost, run⟩ := translate M.steps
  refine lt_of_eq_of_lt ?_ (hard ⟨M.Wire, Unit, l, M.output⟩ ?_ ?_ ?_)
  · simp only [QuantumProgram.prob, run, Law.ex_const]
    exact congrArg p.success (funext fun _ => funext fun _ => by congr)
  · simpa only [QuantumProgram.depth, depth, Nat.cast_zero] using nonneg
  · simpa only [QuantumProgram.gates, gates, Nat.zero_mul, Nat.cast_zero] using product
  · exact (Nat.cast_le.2 cost.le).trans cheap

/-- A quantum program of classical cost 0 changes no wire. -/
theorem isQuantumHard_zero {p : SD} (hard : p.IsHard 0) (Ξ maxDepth : ℝ) : p.IsQuantumHard Ξ 0 maxDepth := by
  intro M _ _ free
  replace free : (M.instructions.map Instruction.classicalCost).sum ≤ 0 := by exact_mod_cast free
  have idle (O f s ψ) : mean O f M.instructions s ψ = normSq ψ * f s := by
    generalize M.instructions = l at free
    induction l generalizing ψ with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons] at free
      replace ih ψ := ih ψ (by omega)
      rcases i with (_ | _ | _ | _) | _ | _ | ⟨n, qubits, outcomes⟩ | _ | _ <;>
        simp only [Instruction.classicalCost, Step.cost, hashGates] at free <;> try omega
      · rw [mean_gates, ih, (actsUnitarily_applyGates _ _).normSq_eq]
      · rw [mean_queries, ih, (actsUnitarily_applyQueries _ _).normSq_eq]
      · obtain rfl : n = 0 := by omega
        have same (x) : s.write outcomes x = s :=
          congrArg (State.mk · s.memory) (funext fun w => Function.extend_apply' _ _ _ fun ⟨i, _⟩ => i.elim0)
        simp only [mean_measure, same, ih, ← Finset.sum_mul, sum_normSq_collapse]
  refine lt_of_eq_of_lt ?_ (hard ⟨M.Wire, [], M.output⟩ (by simp [ClassicalProgram.cost]))
  simp only [QuantumProgram.prob, idle, normSq_zeroState, one_mul, Law.ex_const]
  exact congrArg p.success (funext fun _ => funext fun _ => by congr)

theorem classical_attackers_are_quantum : ClassicalAttackersAreQuantum := by
  rintro L S ⟨Wire, steps, output⟩
  have run (O : L.queries.Oracles) (f s) :
      mean (I := L.queries) (Q := Unit) O f (steps.map .classical) s zeroState =
        f (steps.foldl (Step.run O) s) := by
    induction steps generalizing s with
    | nil => rw [List.map_nil, mean, normSq_zeroState, one_mul]; rfl
    | cons step steps ih => exact ih _
  refine ⟨⟨Wire, Unit, steps.map (Instruction.classical (I := L.queries)), output⟩,
    congrArg List.sum List.map_map, List.sum_eq_zero (by simp [Instruction.gateCount]), ?_⟩
  funext O x
  refine (run O _ _).trans ?_
  split_ifs with h
  exacts [(ite_eq_left (congrFun h ())).symm, (ite_eq_right fun one => h (funext fun _ => one)).symm]

theorem larger_margins_assume_less : LargerMarginsAssumeLess := by
  intro L margin margin' D D' larger shallower hard p hp _ M depth product cost
  have less : p.quantumBaseline / 2 ^ margin' ≤ p.quantumBaseline / 2 ^ margin :=
    div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (by positivity) (pow_le_pow_right₀ one_le_two larger)
  exact hard p hp M (depth.trans (min_le_min (by linarith [(Nat.cast_le (α := ℝ)).2 shallower]) le_rfl))
    (product.trans less)
    (cost.trans (div_le_div_of_nonneg_right less (by positivity)))

/-! ## Deutsch's algorithm -/

/-- Twice the matrix of NOT on the second qubit, followed by a Hadamard gate on both. -/
def signs (z x : Bits (Fin 2)) : ℤ := if z 0 * x 0 + z 1 * (x 1 + 1) = 0 then 1 else -1

def hadamards : Gate (Fin 2) where
  arity := 2
  arity_le := by decide
  qubits := .refl _
  matrix := .of fun z x => signs z x / 2
  unitary := by
    have orthogonal : ∀ x y, ∑ z, signs z x * signs z y = if x = y then 4 else 0 := by
      decide +kernel
    ext x y
    have := congrArg (fun n : ℤ => (n : ℂ) / (2 * 2)) (orthogonal x y)
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div, ← div_mul_div_comm] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Eq.trans ?_ (this.trans (by split <;> norm_num))
    exact Finset.sum_congr rfl fun z _ => by simp

theorem hadamards_apply (ψ : Ket (Bits (Fin 2))) (z) :
    hadamards.apply ψ z = ∑ x, signs z x / 2 * ψ x :=
  Finset.sum_congr rfl fun x _ => congrArg (_ * ψ ·)
    (funext (Function.injective_id.extend_apply x z))

def register : Fin 1 × (Unit ⊕ Unit) ↪ Fin 2 := ⟨fun p => p.2.elim 0 1, by decide⟩

theorem deutsch_algorithm : DeutschAlgorithm := by
  let layer : Instruction oneBitFunction (Empty ⊕ Unit) (Fin 2) :=
    .gates [([], hadamards)] (by simp)
  refine ⟨⟨Unit, Fin 2, [layer, .queries 1 register, layer,
    .measure 1 (fun _ => 0) fun _ => .inr ()], fun _ => .inr ()⟩,
    ⟨[], [layer, .queries 1 register, layer], 0, by simp [layer, Instruction.Reversible], rfl⟩,
    rfl, rfl, rfl, fun f => ?_⟩
  let ψ := hadamards.apply (applyQueries (fun (q : Bits Unit) (_ : Unit) => f (q ())) register
    (hadamards.apply zeroState))
  have asked (φ : Ket (Bits (Fin 2))) (z) : applyQueries (fun (q : Bits Unit) (_ : Unit) => f
      (q ())) register φ z = φ (z + ![0, f (z 0)]) := congrArg (fun y => φ (z + y)) <|
    funext <| Fin.forall_fin_two.2 ⟨register.injective.extend_apply _ _ (0, .inl ()),
    register.injective.extend_apply _ _ (0, .inr ())⟩
  have start (z) : hadamards.apply zeroState z = signs z 0 / 2 := by
    rw [hadamards_apply, Finset.sum_eq_single 0] <;> simp +contextual [zeroState]
  -- The two paths to a wrong answer cancel.
  have cancel (z : Bits (Fin 2)) (wrong : z 0 ≠ f 0 + f 1) : ψ z = 0 := by
    have zero : ∀ (f : Bit → Bit) (z : Bits (Fin 2)), z 0 ≠ f 0 + f 1 →
        ∑ x, signs z x * signs (x + ![0, f (x 0)]) 0 = 0 := by decide +kernel
    refine (hadamards_apply _ z).trans ?_
    simp only [asked, start, div_mul_div_comm, ← Finset.sum_div, ← Int.cast_mul, ← Int.cast_sum,
      zero f z wrong, Int.cast_zero, zero_div]
  have total : normSq ψ = 1 := by
    simp only [ψ, hadamards.actsUnitarily.normSq_eq,
      (actsUnitarily_applyQueries _ register).normSq_eq, normSq_zeroState]
  simp only [QuantumProgram.prob, layer, mean, List.foldl_cons, List.foldl_nil, List.not_mem_nil,
    false_imp_iff, implies_true, ite_true]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
    ((sum_normSq_collapse (fun _ : Fin 1 => 0) ψ).trans total)
  by_cases right : x 0 = f 0 + f 1
  · refine (congrArg _ (ite_eq_left (funext fun _ => Eq.trans ?_ right))).trans (mul_one _)
    exact Function.Injective.extend_apply (f := fun _ : Fin 1 => (.inr () : Empty ⊕ Unit))
      (fun _ _ _ => Subsingleton.elim _ _) x _ 0
  · have never : normSq (collapse (fun _ : Fin 1 => 0) x ψ) = 0 := Finset.sum_eq_zero fun z _ => by
      unfold collapse
      split
      · subst x; simp [cancel z right]
      · simp
    exact (mul_eq_zero_of_left never _).trans never.symm

end ShannonKEM.KEM.Sanity
