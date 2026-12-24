import QuantumOracleQueries.Background.PolynomialSpace.Paths
import QuantumOracleQueries.Definitions.Classes
import Shared.Complexity.Classes.Randomized

/-!
# Polynomial space can do what a quantum computer can

This is the theorem of Bernstein and Vazirani, for promise problems. The acceptance probability of a circuit is a sum over
pairs of paths. Each term is easy to compute, so polynomial space suffices to tell whether the sum is at least one half.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Complexity Shared.Quantum Paths

variable {α : Type} (A : QProgram Empty α fun _ => Bool)

/-- The contribution of a pair of paths. The first half of the coins picks one path, and the second half the other. -/
def Paths.contribution (a : α) (coins : List Bool) : ZMod 8 :=
  let path := follow (A.code a) ((fun _ => false, 0) : Summand (A.qubits a))
  interference (fun z => A.output a (List.ofFn z) = true) (path (coins.take (A.code a).length))
    (path (coins.drop (A.code a).length))

/-- The acceptance probability is a sum over pairs of paths. -/
theorem Paths.prob_eq_sum (a : α) : A.prob Empty.elim a (· = true) =
    (∑ coins : Fin ((A.code a).length + (A.code a).length) → Bool, (ω (contribution A a (List.ofFn coins))).re) /
      2 ^ (A.code a).length := by
  have start : zeros = Summand.ket ((fun _ => false, 0) : Summand (A.qubits a)) := by simp [Summand.ket, zeros]
  have scale (L : ℕ) : ‖(((√2)⁻¹ : ℝ) : ℂ) ^ L‖ ^ 2 = (2 ^ L)⁻¹ := by
    rw [norm_pow, pow_right_comm, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two, inv_pow]
  rw [QProgram.prob, start, codeOp_mulVec_ket, outcomeProb_smul, outcomeProb_sum_ket, scale, div_eq_inv_mul,
    ← Fintype.sum_prod_type']
  exact congrArg _ (Fintype.sum_equiv (Fin.appendEquiv _ _) _ _ fun coins => by
    simp [contribution, Fin.appendEquiv, List.ofFn_fin_append])

/-- Polynomial space tells whether a quantum algorithm is at least as likely to accept as to reject. -/
theorem spaceDec_likely_accepts [Coded α] (efficient : A.IsPolyTime) :
    SpaceDec enc fun a => 1 / 2 ≤ A.prob Empty.elim a (· = true) := by
  obtain ⟨qubits, code, output⟩ := efficient
  refine (spaceDec_le_sum_re (d := contribution A) (m := fun a => (A.code a).length + (A.code a).length)
    (t := fun a => 2 ^ (A.code a).length) (by polytime) (by polytime) (by polytime)).congr fun a => ?_
  rw [prob_eq_sum, le_div_iff₀ (by positivity), one_div_mul_eq_div, Int.cast_pow, Int.cast_ofNat]

/-- **Every problem in `PromiseBQP` is solved by a language in `PSPACE`.** -/
theorem exists_mem_PSPACE_of_mem_promiseBQP {problem : Problem} (h : problem ∈ PromiseBQP) :
    ∃ L ∈ PSPACE, (∀ x ∈ problem.yes, x ∈ L) ∧ ∀ x ∈ problem.no, x ∉ L := by
  obtain ⟨A, efficient, yes, no⟩ := h
  exact ⟨{x | 1 / 2 ≤ A.prob Empty.elim x (· = true)}, mem_PSPACE_iff.2 (spaceDec_likely_accepts A efficient),
    fun x hx => (yes x hx).trans' (by norm_num), fun x hx => not_le.2 ((no x hx).trans_lt (by norm_num))⟩

/-- So a proof that `PromiseBQP ⊈ PromiseBPP` would separate `P` from `PSPACE`. -/
theorem promiseBQP_subset_promiseBPP_of_P_eq_PSPACE (collapse : P = PSPACE) : PromiseBQP ⊆ PromiseBPP := fun problem h => by
  obtain ⟨L, space, solves⟩ := exists_mem_PSPACE_of_mem_promiseBQP h
  have easy : problem.SeparatedIn P := ⟨(· ∈ L), mem_iff_pIn.1 (collapse ▸ space), solves⟩
  exact PromiseProblem.inBPP_iff.2 easy.inBP

end QuantumOracleQueries
