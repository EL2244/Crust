import Shared.Quantum.Algorithms.Examples
import Shared.Quantum.Algorithms.Grover
import Shared.Quantum.Circuits.Gates
import Shared.Cryptography.Definitions.Queries

/-! # Quantum oracles and query algorithms on known cases

This file tests the oracles `standardOracle`, `phaseOracle`, `inPlaceOracle`, `bothWays`, `parallel` and `either`, and
`QueryAlgorithm`. It gives the action of each oracle on basis states, shows when a global phase can be seen, and runs the
algorithms of Deutsch and Grover on their smallest cases. -/

noncomputable section
namespace Shared.Quantum.Sanity.QuantumQueryOracles
open Matrix Finset Function
open scoped Kronecker

/-! ## The oracles on basis states -/

section Oracles
variable {X Y Q R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Q] [DecidableEq Q] [Fintype R]
  [DecidableEq R]

/-- The standard oracle adds the value to the second register. -/
theorem standardOracle_ket [AddCommGroup Y] (H : X → Y) (x : X) (y : Y) :
    standardOracle H *ᵥ ket (x, y) = ket (x, y + H x) := basisMap_mulVec_ket _ _

/-- On strings of `Bool`, the addition that Lean finds is XOR. -/
theorem standardOracle_ket_xor {n : ℕ} (H : X → Fin n → Bool) (x : X) (y : Fin n → Bool) :
    standardOracle H *ᵥ ket (x, y) = ket (x, fun i => xor (y i) (H x i)) := basisMap_mulVec_ket _ _

/-- The phase oracle changes the sign exactly when the control bit and the queried bit are both set. -/
theorem phaseOracle_ket (x : X → Bool) (i : X) (b : Bool) :
    phaseOracle x *ᵥ ket (i, b) = (if b = true ∧ x i = true then (-1 : ℂ) else 1) • ket (i, b) := by
  ext p
  by_cases h : p = (i, b)
  · subst h; simp [phaseOracle]
  · simp [phaseOracle, ket_of_ne h, diagonal_apply_ne _ h]

/-- The in-place oracle applies the permutation, not its inverse. -/
theorem inPlaceOracle_ket (π : Equiv.Perm X) (x : X) : inPlaceOracle π *ᵥ ket x = ket (π x) := basisMap_mulVec_ket _ _

/-- An in-place query leaves the uniform superposition alone, since it permutes equal amplitudes. -/
theorem inPlaceOracle_uniform (π : Equiv.Perm X) : inPlaceOracle π *ᵥ uniformKet X = uniformKet X :=
  basisMap_equiv_mulVec π _

/-- One query to `bothWays π` gives `π y` in the direction `false` and the preimage of `y` in the direction `true`. -/
theorem read_bothWays [AddCommGroup Y] (π : Equiv.Perm Y) (y : Y) :
    (QueryAlgorithm.read (false, y)).prob (standardOracle (bothWays π)) (· = π y) = 1 ∧
    (QueryAlgorithm.read (true, y)).prob (standardOracle (bothWays π)) (π · = y) = 1 := by
  constructor <;> rw [QueryAlgorithm.prob_read] <;> simp [bothWays]

/-- One query in the backward direction inverts a permutation, for the standard oracle and for the in-place one. -/
theorem backward_query [AddCommGroup Y] (π : Equiv.Perm Y) (y : Y) :
    standardOracle (Quantum.bothWays π) *ᵥ ket ((true, y), 0) = ket ((true, y), π.symm y) ∧
    either (inPlaceOracle π) (inPlaceOracle π)ᴴ *ᵥ ket (.inr y) = ket (.inr (π.symm y)) := by
  refine ⟨by simpa [Quantum.bothWays] using standardOracle_ket (Quantum.bothWays π) (true, y) 0, ?_⟩
  rw [inPlaceOracle, conjTranspose_basisMap]
  ext (z | z) <;> simp [either, basisMap_apply, ket_apply]

/-- `Cryptography.bothWays` is the same function with the opposite flag. -/
theorem bothWays_opposite (π : Equiv.Perm Y) (b : Bool) (y : Y) : bothWays π (b, y) = Cryptography.bothWays π (!b, y) := by
  cases b <;> rfl

/-- One layer of `p` parallel queries answers `p` questions. -/
theorem parallel_standardOracle_ket [AddCommGroup Y] (p : ℕ) (H : X → Y) (z : Fin p → X × Y) :
    parallel p (standardOracle H) *ᵥ ket z = ket fun j => ((z j).1, (z j).2 + H (z j).1) := by
  ext w
  simp only [mulVec_ket, parallel, tensorPi_apply, standardOracle, basisMap_apply, ket_apply, funext_iff, prod_ite_zero,
    mem_univ, forall_const, prod_const_one]

/-- Two parallel queries are the Kronecker product. -/
theorem parallel_two (O : Op Q) (y x : Fin 2 → Q) : parallel 2 O y x = (O ⊗ₖ O) (y 0, y 1) (x 0, x 1) := by
  simp [parallel, tensorPi_apply]

/-- A layer without queries does nothing. -/
theorem parallel_zero (O : Op Q) : parallel 0 O = 1 := by
  ext y x; simp [parallel, tensorPi_apply, one_apply, Subsingleton.elim y x]

/-- `either` acts on each summand by the oracle of that summand, and never moves a query to the other one. -/
theorem either_mulVec (O : Op Q) (O' : Op R) (φ : Ket Q) (ψ : Ket R) :
    either O O' *ᵥ Sum.elim φ ψ = Sum.elim (O *ᵥ φ) (O' *ᵥ ψ) := by
  simp [either, fromBlocks_mulVec]

end Oracles

/-! ## Query algorithms -/

section Algorithms
variable {X Y Q Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Q] [DecidableEq Q]

/-- There is no algorithm on an empty query register, so a bound for an oracle with an empty domain says nothing. -/
theorem isEmpty_queryAlgorithm [IsEmpty Q] : IsEmpty (QueryAlgorithm Q Out) :=
  ⟨fun A => not_nonempty_iff.2 ‹_› (A.start_isState.nonempty.map Prod.fst)⟩

/-- The query weight of the algorithm that reads `x` lies on `x` alone, whatever the oracle does. -/
theorem queryWeight_read [AddCommGroup Y] (x x' : X) (O : Op (X × Y)) :
    (QueryAlgorithm.read x).queryWeight O (·.1 = x') = if x = x' then 1 else 0 := by
  change ∑ t ∈ range 1, _ = _
  rw [sum_range_one, QueryAlgorithm.state_zero]
  exact (congrArg (outcomeProb · _) (tensor_ket (x, (0 : Y)) ())).trans (outcomeProb_ket _ _)

/-- An oracle alone does not show its global phase. -/
theorem prob_smul (A : QueryAlgorithm Q Out) (O : Op Q) {c : ℂ} (hc : ‖c‖ = 1) (E : Out → Prop) :
    A.prob (c • O) E = A.prob O E := by
  have state (t : ℕ) : A.state (c • O) t = c ^ t • A.state O t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [A.state_succ, A.state_succ, ih, smul_kronecker, smul_mulVec, mulVec_smul, mulVec_smul, mulVec_smul, smul_smul,
        pow_succ']
  rw [QueryAlgorithm.prob, state, outcomeProb_smul, norm_pow, hc, one_pow, one_pow, one_mul, QueryAlgorithm.prob]

/-- Prepare `U |q⟩`, query, apply `U` again and measure. -/
@[reducible] def interfere (U : Op Q) (hU : IsUnitary U) (q : Q) : QueryAlgorithm Q Q where
  Work := Unit
  queries := 1
  start := tensor (U *ᵥ ket q) (ket ())
  start_isState := (hU.isState_mulVec (isState_ket _)).tensor (isState_ket _)
  step _ := U ⊗ₖ 1
  step_isUnitary _ := hU.kronecker isUnitary_one
  output := Prod.fst

private theorem prob_interfere (U : Op Q) (hU : IsUnitary U) (q : Q) (O : Op Q) (E : Q → Prop) :
    (interfere U hU q).prob O E = outcomeProb (U *ᵥ O *ᵥ U *ᵥ ket q) E := by
  have : (interfere U hU q).state O 1 = tensor (U *ᵥ O *ᵥ U *ᵥ ket q) (ket ()) := by
    rw [QueryAlgorithm.state_succ, QueryAlgorithm.state_zero]
    simp only [kronecker_mulVec_tensor, one_mulVec]
  refine (congrArg (outcomeProb · _) this).trans ?_
  simpa using outcomeProb_tensor (U *ᵥ O *ᵥ U *ᵥ ket q) (ket ()) E fun _ => True

/-- The Hadamard matrix on a register with two values, which `one` tells apart. -/
def hadamardBy {α : Type} (one : α → Bool) : Op α :=
  of fun a b => (((√2)⁻¹ : ℝ) : ℂ) * if one a && one b then -1 else 1

private theorem half (a b : ℂ) : (((√2)⁻¹ : ℝ) : ℂ) * a * ((((√2)⁻¹ : ℝ) : ℂ) * b) = 2⁻¹ * (a * b) := by
  rw [← invSqrtTwo_mul_self]; ring

private theorem unitary_bool : IsUnitary (hadamardBy fun b : Bool => b) := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, hadamardBy, of_apply, Fintype.sum_bool, star_mul', Complex.star_def,
    Complex.conj_ofReal, half]
  cases a <;> cases b <;> norm_num [one_apply]

private theorem unitary_sum : IsUnitary (hadamardBy (Sum.isRight : Unit ⊕ Unit → Bool)) := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, hadamardBy, of_apply, Fintype.sum_sum_type, Fintype.sum_unique, star_mul',
    Complex.star_def, Complex.conj_ofReal, half]
  rcases a with _ | _ <;> rcases b with _ | _ <;> norm_num [one_apply, Sum.inl_ne_inr, Sum.inr_ne_inl]

/-- Controlled access shows the phase: one query to `either 1 O` tells `O = 1` from `O = -1` without error. -/
theorem either_shows_phase : ∃ A : QueryAlgorithm (Unit ⊕ Unit) (Unit ⊕ Unit), A.queries = 1 ∧
    A.prob (either 1 1) (· = .inl ()) = 1 ∧ A.prob (either 1 (-1)) (· = .inl ()) = 0 := by
  refine ⟨interfere _ unitary_sum (.inl ()), rfl, ?_, ?_⟩ <;>
  · rw [prob_interfere, outcomeProb_single]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, hadamardBy, of_apply, either, ket_apply]
    simp [← mul_assoc, half, -Complex.ofReal_inv, invSqrtTwo_mul_self]
    try norm_num

/-- Deutsch's algorithm: one query gives the XOR of two bits without error. -/
theorem deutsch : ∃ A : QueryAlgorithm (Bool × Bool) (Bool × Bool), A.queries = 1 ∧
    ∀ x : Bool → Bool, A.prob (phaseOracle x) (· = (xor (x false) (x true), true)) = 1 := by
  refine ⟨interfere _ (unitary_bool.kronecker isUnitary_one) (false, true), rfl, fun x => ?_⟩
  rw [prob_interfere, outcomeProb_single]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, hadamardBy, of_apply, phaseOracle, ket_apply,
    kroneckerMap_apply, diagonal_apply, one_apply]
  cases x false <;> cases x true <;> simp [← mul_assoc, half, -Complex.ofReal_inv, invSqrtTwo_mul_self] <;> norm_num

/-- One query finds the marked position among four with certainty. -/
theorem one_query_finds_one_of_four : ∃ A : QueryAlgorithm (Fin 4 × Bool) (Fin 4), A.queries ≤ 1 ∧
    ∀ m, A.prob (phaseOracle fun i => decide (i = m)) (· = m) = 1 := by
  obtain ⟨A, few, h⟩ := grover_search (Fin 4) 1
  refine ⟨A, few, fun m => ?_⟩
  have found := h (fun i => decide (i = m)) (Real.pi / 6) (by
    simp only [decide_eq_true_eq]
    rw [pr_unif_eq, Real.sin_pi_div_six]; norm_num)
  rw [show (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two] at found
  simpa using found

end Algorithms

end Shared.Quantum.Sanity.QuantumQueryOracles
