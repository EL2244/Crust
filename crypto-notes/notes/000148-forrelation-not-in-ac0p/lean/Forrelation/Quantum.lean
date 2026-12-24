import Forrelation.Statements
import Shared.Probability.Fourier.Cube
import Shared.Probability.Concentration.Hoeffding
import Shared.Quantum.Algorithms.Composition
import Shared.Quantum.Circuits.Parallel
import Shared.Quantum.Programs.Reflection

/-!
# Forrelation is easy for a quantum computer

Write a list of signs `x` as the state `|x⟩ = ∑ xᵢ |i⟩ / √N`. Then the forrelation is the inner product `⟨x| H |y⟩`. One
query prepares `(|0⟩|x⟩ + |1⟩|y⟩) / √2`. We apply `H` on the second branch, and let the two branches interfere. This is the
algorithm of Aaronson and Ambainis, as recalled in the proof of Theorem 1.2.
-/

noncomputable section
namespace Forrelation
open Finset Matrix Shared.Quantum
open scoped Kronecker

/-! ## Interference between two branches -/

theorem isUnitary_hadamardOp : IsUnitary hadamardOp := by
  have square := invSqrtTwo_mul_self
  have real : star (((√2)⁻¹ : ℝ) : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  unfold hadamardOp
  generalize (((√2)⁻¹ : ℝ) : ℂ) = r at square real
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_bool, star_mul', real]
  cases a <;> cases b <;> simp [square] <;> norm_num

/-- After a Hadamard gate on the first qubit of `(|0⟩φ₀ + |1⟩φ₁) / √2`, it shows 0 with probability
`(1 + Re ⟨φ₀|φ₁⟩) / 2`. -/
theorem hadamard_test {ι : Type} [Fintype ι] [DecidableEq ι] (φ : Bool → Ket ι) (unit : ∀ b, IsState (φ b)) :
    outcomeProb (hadamardOp ⊗ₖ (1 : Op ι) *ᵥ fun v => (((√2)⁻¹ : ℝ) : ℂ) * φ v.1 v.2) (·.1 = false) =
      (1 + (braket (φ false) (φ true)).re) / 2 := by
  have branch (i : ι) : (hadamardOp ⊗ₖ (1 : Op ι) *ᵥ fun v => (((√2)⁻¹ : ℝ) : ℂ) * φ v.1 v.2) (false, i) =
      ((2⁻¹ : ℂ) • (φ false + φ true)) i := by
    rw [kronecker_one_mulVec, ← invSqrtTwo_mul_self]
    simp only [mulVec, dotProduct, hadamardOp, of_apply, Fintype.sum_bool, Bool.false_and, Bool.false_eq_true, ite_false,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [outcomeProb_eq_sum_fst, Fintype.sum_bool]
  simp only [branch, Bool.true_eq_false, outcomeProb_false, outcomeProb_true]
  rw [normSq_smul, normSq_add, unit false, unit true]
  norm_num
  ring

/-! ## The algorithm -/

variable {k : ℕ}

/-- The first list `|x⟩` or the second list `|y⟩` of the input, as a quantum state. -/
def listState (z : Input k) (b : Bool) : Ket (Position k) := fun i => (bitSign (z (b, i)) : ℝ) * uniformKet _ i

theorem isState_listState (z : Input k) (b : Bool) : IsState (listState z b) :=
  Eq.trans (sum_congr rfl fun i _ => by cases h : z (b, i) <;> simp [listState, h]) (isState_uniformKet (ι := Position k))

theorem hadamardTransform_eq_walshHadamard (i j : Position k) : hadamardTransform (Fin k) i j = walshHadamard k i j := by
  rw [hadamardTransform_apply, walshHadamard, of_apply, Fintype.card_fin, div_eq_inv_mul, Complex.ofReal_mul,
    Complex.ofReal_prod]
  exact congrArg _ (prod_congr rfl fun a _ => by cases i a && j a <;> simp)

/-- The forrelation is `⟨x| H |y⟩`. -/
theorem braket_listState (z : Input k) :
    braket (listState z false) (hadamardTransform (Fin k) *ᵥ listState z true) = forr z := by
  have uniform (i : Position k) : uniformKet _ i = (((√(2 ^ k))⁻¹ : ℝ) : ℂ) := by simp [uniformKet]
  have real (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r
  have square : ((2 : ℝ) ^ k)⁻¹ = (√(2 ^ k))⁻¹ * (√(2 ^ k))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [forr, div_eq_mul_inv, square]
  simp only [braket_def, listState, uniform, mulVec, dotProduct, hadamardTransform_eq_walshHadamard, star_mul', real,
    Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Nothing on the first branch, and `H` on the second. -/
def transformSecond (k : ℕ) : Bool → Op (Position k)
  | false => 1
  | true => hadamardTransform (Fin k)

theorem isUnitary_transformSecond : ∀ b, IsUnitary (transformSecond k b)
  | false => isUnitary_one
  | true => isUnitary_hadamardTransform

/-- Query all the variables in superposition, transform the second list, interfere, and accept if the first qubit shows 0. -/
@[reducible] def oneQueryAlgorithm (k : ℕ) : QueryAlgorithm (Variable k × Bool) Bool where
  Work := Unit
  queries := 1
  start := tensor (tensor (uniformKet _) (ket true)) (ket ())
  start_isState := (isState_uniformKet.tensor (isState_ket _)).tensor (isState_ket _)
  step _ := (hadamardOp ⊗ₖ (1 : Op (Position k)) * controlled (transformSecond k)) ⊗ₖ (1 : Op Bool) ⊗ₖ (1 : Op Unit)
  step_isUnitary _ := (((IsIsometry.kronecker isUnitary_hadamardOp isUnitary_one).mul
    (isIsometry_controlled isUnitary_transformSecond)).kronecker isUnitary_one).kronecker isUnitary_one
  output outcome := !outcome.1.1.1

theorem acceptance_oneQueryAlgorithm (z : Input k) :
    (oneQueryAlgorithm k).acceptance (phaseOracle z) = (1 + forr z) / 2 := by
  have queried : phaseOracle z *ᵥ tensor (uniformKet _) (ket true) =
      tensor (fun v => (((√2)⁻¹ : ℝ) : ℂ) * listState z v.1 v.2) (ket true) := by
    funext ⟨v, b⟩
    have uniform : uniformKet _ v = (((√2)⁻¹ : ℝ) : ℂ) * uniformKet _ v.2 := by simp [uniformKet, mul_comm]
    cases b <;> cases h : z v <;> simp [phaseOracle, mulVec_diagonal, listState, ket_apply, uniform, h]
  have transformed : (controlled (transformSecond k) *ᵥ fun v => (((√2)⁻¹ : ℝ) : ℂ) * listState z v.1 v.2) =
      fun v => (((√2)⁻¹ : ℝ) : ℂ) * (transformSecond k v.1 *ᵥ listState z v.1) v.2 :=
    funext fun v => (controlled_mulVec _ _ v).trans (congrFun (mulVec_smul _ (((√2)⁻¹ : ℝ) : ℂ) (listState z v.1)) v.2)
  have ancillas (ψ : Ket (Variable k)) :
      outcomeProb (tensor (tensor ψ (ket true)) (ket ())) (fun o => (!o.1.1.1) = true) = outcomeProb ψ (·.1 = false) := by
    simp [outcomeProb, Fintype.sum_prod_type, ket_apply]
  rw [QueryAlgorithm.acceptance, QueryAlgorithm.prob, QueryAlgorithm.state_succ, QueryAlgorithm.state_zero]
  simp only [kronecker_mulVec_tensor, queried, one_mulVec, ← mulVec_mulVec, transformed]
  rw [ancillas, hadamard_test _ fun b => IsIsometry.isState_mulVec (isUnitary_transformSecond b) (isState_listState z b)]
  simp [transformSecond, braket_listState]

theorem one_query : OneQuery := fun k => ⟨oneQueryAlgorithm k, rfl, acceptance_oneQueryAlgorithm⟩

/-! ## Repetition -/

/-- A hundred trials tell the probability 0.75 from 0.55, by Hoeffding's inequality. -/
theorem hundred_trials (μ : Law Bool) :
    (3 / 4 ≤ μ.pr (· = true) → 2 / 3 ≤ (μ.iid (Fin 100)).pr fun runs => (65 : ℝ) < #{i | runs i = true}) ∧
      (μ.pr (· = true) ≤ 11 / 20 → ((μ.iid (Fin 100)).pr fun runs => (65 : ℝ) < #{i | runs i = true}) ≤ 1 / 3) := by
  have tail : Real.exp (-(2 * #(univ : Finset (Fin 100)) * (1 / 10) ^ 2)) ≤ 1 / 3 := by
    rw [Real.exp_neg, one_div (3 : ℝ), card_univ, Fintype.card_fin]
    exact inv_anti₀ three_pos (le_trans (by norm_num) (Real.add_one_le_exp _))
  refine ⟨fun high => ?_, fun low => ?_⟩
  · have rare : ((μ.iid (Fin 100)).pr fun runs => ¬(65 : ℝ) < #{i | runs i = true}) ≤ 1 / 3 :=
      ((Law.hoeffding_count_lower (fun _ => μ) univ (fun _ b => b = true) (fun _ _ => high) (by norm_num)).trans tail).trans'
        (Law.pr_mono _ fun runs few => (not_lt.1 few).trans (by norm_num))
    rw [Law.pr_not] at rare
    linarith
  · have rare :=
      (Law.hoeffding_count_upper (fun _ => μ) univ (fun _ b => b = true) (fun _ _ => low) (by norm_num)).trans tail
    exact rare.trans' (Law.pr_mono _ fun runs many => le_trans (by norm_num) many.le)

/-- One run accepts with probability at least 0.8, or at most 0.505. -/
theorem constant_queries : ConstantQueries := by
  refine ⟨100, fun k => ?_⟩
  have repeated := ((oneQueryAlgorithm k).hasQueryAlgorithm isUnitary_phaseOracle).iid isUnitary_phaseOracle 100
  obtain ⟨A, few, prob⟩ := repeated.map fun runs => decide ((65 : ℝ) < #{i | runs i = true})
  have once (z : Input k) : ((oneQueryAlgorithm k).law _ (isUnitary_phaseOracle z)).pr (· = true) = (1 + forr z) / 2 :=
    (QueryAlgorithm.pr_law ..).trans (acceptance_oneQueryAlgorithm z)
  refine ⟨A, few, fun z (yes : 3 / 5 ≤ forr z) => ?_, fun z (no : |forr z| ≤ 1 / 100) => ?_⟩
  all_goals simp only [QueryAlgorithm.acceptance, prob, Law.pr_map, decide_eq_true_eq]
  · exact (hundred_trials _).1 (by linarith [once z])
  · exact (hundred_trials _).2 (by linarith [once z, le_abs_self (forr z)])

end Forrelation
