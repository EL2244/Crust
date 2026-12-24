import NoQuantumKEM.Background.Outputs

/-!
# Classical computation inside the model

Two algorithms, written out as `QueryChannel`s, from which most of the examples are built.
-/

noncomputable section
namespace NoQuantumKEM.Sanity
open Matrix Shared.Quantum
open scoped Kronecker

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The state of a register that holds the classical value `a`. -/
def basisState (a : α) : Op α := ketbra (ket a) (ket a)

theorem one_eq_basisState : (1 : Op Unit) = basisState () := by ext; simp [basisState, ketbra_apply]

theorem basisState_kronecker (a : α) (b : β) : basisState a ⊗ₖ basisState b = basisState (a, b) := by
  simp only [basisState, ← ketbra_tensor, tensor_ket]

theorem branch_basisState (a s : α) (b : β) :
    branch (basisState (a, b)) s = (if a = s then 1 else 0 : ℝ) • basisState b := by
  ext
  by_cases same : a = s <;> simp [← basisState_kronecker, branch_kronecker, same] <;>
    simp [basisState, ketbra_apply, ket_apply, eq_comm (a := s), same]

theorem traceRight_basisState [Fintype β] (a : α) (b : β) : traceRight (basisState (a, b)) = basisState a :=
  basisState_kronecker a b ▸ (isState_ket b).isDensity.traceRight_kronecker _

theorem trace_basisState [Fintype α] (a : α) : (basisState a).trace = 1 := (isState_ket a).isDensity.trace_eq_one

theorem expectation_basisState [Fintype α] (E : α → Prop) (a : α) [Decidable (E a)] :
    expectation (proj E) (basisState a) = if E a then 1 else 0 := by
  rw [basisState, expectation_proj_ketbra, outcomeProb_ket]

theorem conj_basisState [Fintype α] {V : Matrix β α ℂ} {a : α} {b : β} (h : V *ᵥ ket a = ket b) :
    V * basisState a * Vᴴ = basisState b := by
  rw [basisState, conj_ketbra, h, basisState]

end

variable {Q In Out : Type} [Fintype Q] [DecidableEq Q] [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- On the input `a`, put `ask a` in the query register, query once, and output `answer` of what comes back. -/
@[reducible] def askOnce (ask : In → Q) (answer : Q → Out) : QueryChannel Q In Out where
  Work := In
  Discarded := Q × In
  queries := 1
  prepare := basisMap fun a => (ask a, a)
  prepare_isIsometry := isIsometry_basisMap fun _ _ => congrArg Prod.snd
  step _ := 1
  step_isUnitary _ := isUnitary_one
  finish := basisMap fun z => (answer z.1, z)
  finish_isIsometry := isIsometry_basisMap fun _ _ => congrArg Prod.snd

theorem run_askOnce (ask : In → Q) (answer : Q → Out) (oracle : Q → Q) (a : In) :
    (askOnce ask answer).run (basisMap oracle) (basisState a) = basisState (answer (oracle (ask a))) := by
  refine (congrArg traceRight (conj_basisState ?_)).trans (traceRight_basisState _ (oracle (ask a), a))
  simp only [QueryChannel.isometry, evolve, ← mulVec_mulVec, basisMap_mulVec_ket, one_mulVec]
  rw [← tensor_ket, kronecker_mulVec_tensor, basisMap_mulVec_ket, one_mulVec, tensor_ket, basisMap_mulVec_ket]

variable [Nonempty Q]

/-- Output `f` of the input, without queries. -/
@[reducible] def compute (f : In → Out) : QueryChannel Q In Out where
  Work := In
  Discarded := Q × In
  queries := 0
  prepare := basisMap fun a => (Classical.arbitrary Q, a)
  prepare_isIsometry := isIsometry_basisMap fun _ _ => congrArg Prod.snd
  step _ := 1
  step_isUnitary _ := isUnitary_one
  finish := basisMap fun z => (f z.2, z)
  finish_isIsometry := isIsometry_basisMap fun _ _ => congrArg Prod.snd

theorem run_compute (f : In → Out) (O : Op Q) (a : In) : (compute f).run O (basisState a) = basisState (f a) := by
  refine (congrArg traceRight (conj_basisState ?_)).trans (traceRight_basisState _ (Classical.arbitrary Q, a))
  simp only [QueryChannel.isometry, evolve, ← mulVec_mulVec, basisMap_mulVec_ket, one_mulVec]

/-- A classical computation measures its input. -/
theorem run_compute_eq_sum (f : In → Out) (O : Op Q) (ρ : Op In) :
    (compute f).run O ρ = ∑ a, ρ a a • basisState (f a) := by
  ext o o'
  have isometry : (compute f).isometry O = basisMap fun a => (f a, Classical.arbitrary Q, a) := by
    simp only [QueryChannel.isometry, evolve_zero, Matrix.mul_one, basisMap_mul_basisMap, Function.comp_def]
  rw [QueryChannel.run, isometry, traceRight_apply, Fintype.sum_prod_type, Finset.sum_comm, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => (Fintype.sum_eq_single (Classical.arbitrary Q) fun q other => ?_).trans ?_
  · simp [Matrix.mul_apply, basisMap_apply, other]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single a fun _ other => by simp [basisMap_apply, other.symm],
      Matrix.mul_apply, Fintype.sum_eq_single a fun _ other => by simp [basisMap_apply, other.symm]]
    by_cases o = f a <;> by_cases o' = f a <;> simp [basisMap_apply, basisState, ketbra_apply, ket_apply, *]

theorem prob_compute (f : In → Out) (O : Op Q) (a : In) (E : Out → Prop) [Decidable (E (f a))] :
    (compute f).prob O (basisState a) E = if E (f a) then 1 else 0 := by
  rw [QueryChannel.prob, run_compute, expectation_basisState]

end NoQuantumKEM.Sanity
