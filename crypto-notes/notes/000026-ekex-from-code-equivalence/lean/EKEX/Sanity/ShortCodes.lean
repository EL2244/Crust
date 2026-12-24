import EKEX.Quantum.Solver
import EKEX.Cost.Codes
import EKEX.Sanity.BlindSolver

/-! # The assumption has content

A solver can win: at a small length, a table of all instances finds the permutation. And blind solvers exist. -/

noncomputable section
namespace EKEX
open Complexity Shared.Quantum
set_option exponentiation.threshold 1000

theorem short_codes_are_easy (G : EKEX.GateSet) (k : ℕ) : ¬PCE G 37 8 k 800 := by
  classical
  let solve (x : Code 37 (Fin 8) × Code 37 (Fin 8)) : Fin 8 → Fin 8 :=
    if h : ∃ π : Equiv.Perm (Fin 8), x.1.restrict π = x.2 then h.choose else id
  letI : Fintype (Code 37 (Fin 8) × Code 37 (Fin 8)) := Fintype.ofFinite _
  have input : len (Code 37 (Fin 8) × Code 37 (Fin 8)) ≤ 768 := by circuit
  have output : len (Fin 8 → Fin 8) ≤ 32 := by circuit
  have count : Fintype.card (Code 37 (Fin 8) × Code 37 (Fin 8)) ≤ 2 ^ 768 :=
    card_le_two_pow_len.trans (Nat.pow_le_pow_right (by norm_num) input)
  have table : HasCirc solve (2 ^ 768 * 2 ^ 10) := (HasCirc.table solve).mono (Nat.mul_le_mul count (by omega))
  refine Quantum.not_PCE ((quantum_of_circuit table (by omega)).mono (by push_cast; norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_
  refine (Law.pr_eq_zero _ fun H => not_not.2 ?_).trans_le (by positivity)
  have wins (X : Code 37 (Fin 8)) (π : Equiv.Perm (Fin 8)) :
      ∃ π' : Equiv.Perm (Fin 8), solve (X, X.restrict π) = π' ∧ X.restrict π' = X.restrict π :=
    have h : ∃ π' : Equiv.Perm (Fin 8), X.restrict π' = X.restrict π := ⟨π, rfl⟩
    ⟨h.choose, dite_eq_left h, h.choose_spec⟩
  simp only [Law.pr_pure, wins, ite_true, Law.ex_const]
  norm_num

/-- The solver that does nothing is blind. -/
theorem exists_blind_solver (G : EKEX.GateSet) (N : ℕ) : ∃ A : Solver G 37 N, A.Blind := by
  classical
  letI := Fintype.ofFinite (Idx (Fin N → Fin N))
  refine ⟨⟨_, [], (Fintype.equivFin _).toEmbedding.trans ⟨.inr, Sum.inr_injective⟩⟩, fun H x y E => ?_⟩
  simp only [OracleCircuitAlgorithm.prob, OracleCircuitAlgorithm.probWithAdvice, QOracleCircuit.op, Matrix.one_mulVec,
    inputState_zeros, outcomeProb_ket]
  rfl

end EKEX
