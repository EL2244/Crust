import FourierGrowth.Forrelation.Blocks
import FourierGrowth.Forrelation.Hadamard
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Probability.Concentration.Hoeffding
/-!
# The quantum algorithm of Aaronson and Ambainis

One run carries out the definition of the forrelation on the amplitudes of `m` qubits. A query multiplies them by a
string of signs, and a Hadamard gate on each qubit takes their Fourier transform. After ℓ queries the forrelation is the
amplitude of the outcome 0. The algorithm makes a constant number of runs, and counts how often this outcome occurs.
-/
noncomputable section
namespace FourierGrowth.Forrelation
open Complexity Finset Shared.Quantum
open scoped Matrix

variable {ℓ m n : ℕ}

/-! ## The algorithm -/

/-- A list of standard gates and queries, each with the numbers of its qubits. -/
abbrev Code (ℓ : ℕ) := List ((ℕ ⊕ Fin ℓ) × List ℕ)

/-- A Hadamard gate, which is standard gate number 3, on each of the qubits. -/
def hadamards (ℓ : ℕ) (qubits : List ℕ) : Code ℓ := qubits.flatMap fun i => [(.inl 3, [i])]

/-- One run queries the strings in turn, with Hadamard gates before, between and after the queries. -/
def run (ℓ : ℕ) (qubits : List ℕ) : Code ℓ :=
  hadamards ℓ qubits ++ (List.finRange ℓ).flatMap fun j => (.inr j, qubits) :: hadamards ℓ qubits

/-- Make `R` runs, each on its own `m` qubits, and accept if at least `T` of them have the outcome 0. -/
def program (ℓ R T : ℕ) : QuantumAlgorithm ℓ where
  qubits m := R * m
  code m := (List.finRange R).flatMap fun r : Fin R => run ℓ (List.ofFn fun i : Fin m => i.val + m * r.val)
  output m outcome := T ≤ #{r : Fin R | ∀ i : Fin m, outcome.getD (i.val + m * r.val) false = false}

/-! ## Its cost -/

theorem isPolyTime_program (ℓ R T : ℕ) : (program ℓ R T).IsPolyTime := by
  constructor <;> simp only [program] <;> polytime

theorem queries_program (ℓ R T m : ℕ) : queries (program ℓ R T) m = R * ℓ := by
  have free (qubits : List ℕ) : (hadamards ℓ qubits).countP (·.1.isRight) = 0 := by
    simp [hadamards, List.countP_flatMap, Function.comp_def]
  simp [queries, program, run, List.countP_flatMap, List.countP_cons, Function.comp_def, free]

/-! ## The operator of one run -/

variable (x : Position ℓ m → Bool)

/-- The operator that queries the listed strings, and takes the Fourier transform after each query. -/
def rounds : List (Fin ℓ) → Op (Index m)
  | [] => 1
  | j :: rest => rounds rest * hadamardTransform (Fin m) * Matrix.diagonal fun a => if x (j, a) then -1 else 1

/-- The operator of one run. -/
def runOp : Op (Index m) := rounds x (List.finRange ℓ) * hadamardTransform (Fin m)

theorem isUnitary_queryGate (j : Fin ℓ) : IsUnitary (queryGate x j).matrix :=
  isUnitary_diagonal fun a => by split_ifs <;> simp

theorem isUnitary_runOp : IsUnitary (runOp x) := by
  refine IsIsometry.mul ?_ isUnitary_hadamardTransform
  induction List.finRange ℓ with
  | nil => exact isUnitary_one
  | cons j rest ih => exact (ih.mul isUnitary_hadamardTransform).mul (isUnitary_queryGate x j)

theorem codeOp_hadamards (O : Fin ℓ → QGate) (w : Fin m ↪ Fin n) :
    codeOp (Sum.elim numberedGate O) n (hadamards ℓ (numbers w)) = onWires w (hadamardTransform (Fin m)) := by
  rw [hadamards, numbers, List.ofFn_eq_map, List.flatMap_map, hadamardTransform, qubitwise_eq, onWires_onWires]
  exact codeOp_blocks _ _ _ fun i => (Matrix.one_mul _).trans (gateAt_ofFn .hadamard (wire₁ (w i)))

theorem codeOp_run (w : Fin m ↪ Fin n) :
    codeOp (Sum.elim numberedGate (queryGate x)) n (run ℓ (numbers w)) = onWires w (runOp x) := by
  rw [run, runOp, codeOp_append, codeOp_hadamards, onWires_mul]
  refine congrArg (· * _) ?_
  induction List.finRange ℓ with
  | nil => exact (onWires_one w).symm
  | cons j rest ih =>
    rw [List.flatMap_cons, List.cons_append, codeOp, codeOp_append, ih, codeOp_hadamards, rounds, onWires_mul,
      onWires_mul]
    exact congrArg _ (gateAt_ofFn (queryGate x j) w)

/-! ## The forrelation is an amplitude -/

/-- The vector with the amplitudes v / √N. -/
def state (v : Index m → ℝ) : Ket (Index m) := fun a => (v a / √(2 ^ m) : ℝ)

theorem hadamardTransform_state (v : Index m → ℝ) : hadamardTransform (Fin m) *ᵥ state v = state (hadamard v) := by
  have entries (a b : Index m) : hadamardTransform (Fin m) a b = entry a b := by
    rw [hadamardTransform_apply, entry, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_prod, Fintype.card_fin]
    exact congrArg _ (prod_congr rfl fun i _ => by cases a i && b i <;> simp)
  funext a
  rw [state, hadamard_eq, sum_div, Complex.ofReal_sum]
  exact sum_congr rfl fun b _ => by rw [mul_div_assoc, Complex.ofReal_mul, ← entries]; rfl

/-- A round multiplies the amplitudes by the next string and takes their Fourier transform. -/
theorem rounds_cons_state (j : Fin ℓ) (rest : List (Fin ℓ)) (v : Index m → ℝ) :
    rounds x (j :: rest) *ᵥ state v = rounds x rest *ᵥ state (hadamard fun a => v a * bitSign (x (j, a))) := by
  rw [rounds, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hadamardTransform_state]
  refine congrArg _ (congrArg _ (funext fun a => ?_))
  cases h : x (j, a) <;> simp [Matrix.mulVec_diagonal, state, h, neg_div]

theorem rounds_amplitude (rest : List (Fin ℓ)) (v : Index m → ℝ) :
    (rounds x rest *ᵥ state (hadamard v)) (fun _ => false) =
      forrelationOf (v :: rest.map fun j a => bitSign (x (j, a))) := by
  induction rest generalizing v with
  | nil =>
    rw [rounds, Matrix.one_mulVec, state, hadamard, div_div, Real.mul_self_sqrt (by positivity)]
    exact congrArg Complex.ofReal (by simp [forrelationOf, ex_unif])
  | cons j rest ih => rw [rounds_cons_state, ih]; rfl

/-- **After one run, the amplitude of the outcome 0 is the forrelation.** -/
theorem runOp_amplitude (strings : 0 < ℓ) : (runOp x *ᵥ zeros) (fun _ => false) = forrelation x := by
  obtain ⟨j, rest, all⟩ := List.exists_cons_of_length_pos (l := List.finRange ℓ) (by simpa using strings)
  have start : uniformKet (Index m) = state fun _ => 1 := funext fun _ => by simp [state, uniformKet]
  rw [runOp, forrelation, List.ofFn_eq_map, all, ← Matrix.mulVec_mulVec, hadamardTransform_mulVec_zeros, start,
    rounds_cons_state, rounds_amplitude]
  simp only [one_mul, List.map_cons]

/-! ## The probability of acceptance -/

/-- The algorithm counts the successes in `R` independent trials, whose chance is the square of the forrelation. -/
theorem prob_program (strings : 0 < ℓ) (R T : ℕ) :
    ∃ μ : Law (Index m), μ.pr (· = fun _ => false) = forrelation x ^ 2 ∧
      (program ℓ R T).prob (queryGate x) m (· = true) =
        (μ.iid (Fin R)).pr fun outcome => T ≤ #{r | outcome r = fun _ => false} := by
  have one : IsState (runOp x *ᵥ zeros) := (isUnitary_runOp x).isState_mulVec isState_zeros
  refine ⟨one.law, ?_, ?_⟩
  · rw [pr_outcome, runOp_amplitude x strings]
    simp
  · have op : codeOp (Sum.elim numberedGate (queryGate x)) (R * m) ((program ℓ R T).code m) =
        onWires finProdFinEquiv.toEmbedding (blockwise fun _ => runOp x) :=
      codeOp_blocks _ _ _ fun r => codeOp_run x ((Function.Embedding.sectR r _).trans finProdFinEquiv.toEmbedding)
    have read (z : Fin (R * m) → Bool) (r : Fin R) (i : Fin m) :
        (List.ofFn z).getD (i.val + m * r.val) false = z (finProdFinEquiv (r, i)) :=
      (List.getD_eq_getElem _ _ ((finProdFinEquiv (r, i)).2.trans_eq List.length_ofFn.symm)).trans
        (List.getElem_ofFn _)
    rw [← outcomeProb_blocks finProdFinEquiv one, ← op]
    refine congrArg (outcomeProb _) (funext fun z : Fin (R * m) → Bool => ?_)
    simp only [program, read, decide_eq_true_eq, funext_iff]
    rfl

/-- A number of trials that depends only on `low < high` tells these two chances of success apart. -/
theorem exists_trials {low high : ℝ} (gap : low < high) :
    ∃ R T : ℕ, ∀ {α : Type} (μ : Law α) (E : α → Prop) [DecidablePred E],
      (high ≤ μ.pr E → 2 / 3 ≤ (μ.iid (Fin R)).pr fun trial => T ≤ #{r | E (trial r)}) ∧
      (μ.pr E ≤ low → ((μ.iid (Fin R)).pr fun trial => T ≤ #{r | E (trial r)}) ≤ 1 / 3) := by
  obtain ⟨ε, pos, rfl⟩ : ∃ ε > (0 : ℝ), high = low + 2 * ε := ⟨(high - low) / 2, by linarith, by ring⟩
  obtain ⟨R, large⟩ := exists_nat_ge (3 / ε ^ 2)
  have trials : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) large
  rw [div_le_iff₀ (by positivity)] at large
  have small : 2 * Real.exp (-(2 * R * ε ^ 2)) ≤ 1 / 3 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (2 * R * ε ^ 2)]
  refine ⟨R, ⌈(low + ε) * R⌉₊, fun μ E _ => ?_⟩
  have far := Law.hoeffding_frequency (μ := μ) (ι := Fin R) E pos.le
  rw [Fintype.card_fin] at far
  simp only [Nat.ceil_le, ← le_div_iff₀ trials]
  constructor <;> intro chance
  · have wrong : (μ.iid (Fin R)).pr (fun trial => ¬low + ε ≤ (#{r | E (trial r)} : ℝ) / R) ≤ _ :=
      le_trans (Law.pr_mono _ fun trial h => le_abs.2 (.inr (by linarith [not_le.1 h]))) far
    rw [Law.pr_not] at wrong
    linarith
  · exact le_trans (Law.pr_mono _ fun trial h => le_abs.2 (.inl (by linarith))) (far.trans small)

/-- **The problem is easy for quantum algorithms**, since a run succeeds with probability at least yes² or at most
no². -/
theorem easy_for_quantum {yes no : ℝ} (strings : 0 < ℓ) (nonneg : 0 ≤ no) (gap : no < yes) :
    ∃ (A : QuantumAlgorithm ℓ) (q : ℕ), A.IsPolyTime ∧ (∀ m, queries A m ≤ q) ∧
      QuantumSolvesForrelation yes no A := by
  obtain ⟨R, T, apart⟩ := exists_trials (pow_lt_pow_left₀ gap nonneg two_ne_zero)
  refine ⟨program ℓ R T, R * ℓ, isPolyTime_program ℓ R T, fun m => (queries_program ℓ R T m).le, fun m x => ?_⟩
  obtain ⟨μ, square, accept⟩ := prob_program x strings R T
  obtain ⟨often, rarely⟩ := apart μ (· = fun _ => false)
  rw [square] at often rarely
  rw [accept]
  exact ⟨fun high => often (pow_le_pow_left₀ (nonneg.trans gap.le) high 2),
    fun low => rarely (sq_abs (forrelation x) ▸ pow_le_pow_left₀ (abs_nonneg _) low 2)⟩

end FourierGrowth.Forrelation
