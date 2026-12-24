import Shared.LinearAlgebra.Orthonormal
import QuantumEvenMansour.Reductions.Outcomes

/-! # One classical query, followed by superposition queries

A flag in the workspace says that the classical question has been asked. -/

noncomputable section
namespace QuantumEvenMansour.Grover
open Matrix Finset Shared.Quantum Reduction
open scoped Kronecker
variable {Q W C R Out : Type}

/-- The state `v`, with the flag raised. -/
def flagged (v : Ket (Q × W)) : Ket (Q × W × Bool) := tensor v (ket true) ∘ (Equiv.prodAssoc Q W Bool).symm

theorem flagged_apply (v : Ket (Q × W)) (p : Q × W × Bool) : flagged v p = v (p.1, p.2.1) * ket true p.2.2 := rfl

/-- `V`, with the flag left alone. -/
def besideFlag (V : Op (Q × W)) : Op (Q × W × Bool) :=
  (V ⊗ₖ (1 : Op Bool)).submatrix (Equiv.prodAssoc Q W Bool).symm (Equiv.prodAssoc Q W Bool).symm

variable [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W] [Fintype Out]

theorem isUnitary_besideFlag {V : Op (Q × W)} (h : IsUnitary V) : IsUnitary (besideFlag V) :=
  isIsometry_of_normSq fun v => by
    rw [besideFlag, submatrix_mulVec_equiv, normSq_comp_equiv,
      (IsIsometry.kronecker h (isUnitary_one (ι := Bool))).normSq_mulVec, normSq_comp_equiv]

omit [DecidableEq Q] in
theorem besideFlag_query (V : Op (Q × W)) (O : Op Q) (v : Ket (Q × W)) :
    besideFlag V *ᵥ O ⊗ₖ (1 : Op (W × Bool)) *ᵥ flagged v = flagged (V *ᵥ O ⊗ₖ (1 : Op W) *ᵥ v) := by
  have queried : O ⊗ₖ (1 : Op (W × Bool)) *ᵥ flagged v = flagged (O ⊗ₖ (1 : Op W) *ᵥ v) := by
    funext p
    simp only [flagged_apply, kronecker_one_mulVec]
    simp only [mulVec, dotProduct, sum_mul, mul_assoc]
  rw [queried, besideFlag, submatrix_mulVec_equiv, flagged, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    kronecker_mulVec_tensor, one_mulVec, flagged]

open Classical in
/-- Measures in the computational basis, and returns `f` of the outcome. -/
def readOut (f : W → Out) : FinalMeasurement W Unit Out := ⟨fun _ out => proj (f · = out), fun _ => isPOVM_proj f⟩

theorem prob_readOut (f : W → Out) (v : Ket W) (out : Out) : (readOut f).prob v () out = outcomeProb v (f · = out) :=
  expectation_proj_ketbra _ v

variable [Fintype C] [Zero R]

/-- When the outcome of the measurement is certain, only one branch is left. -/
theorem sum_next_of_certain (A : Q1Algorithm Q C R) (O : Op Q) (reply : C → R) (t : ℕ) {F : Ket (Q × A.Work) → ℝ}
    (zero : F 0 = 0) (v : Ket (Q × A.Work)) (a : Option C) (sure : ∀ p, A.ask p ≠ a → v p = 0) :
    ∑ a', F (next A O t a' (a'.elim 0 reply) v) =
      F (A.step t (a.map reply) *ᵥ a.elim (O ⊗ₖ (1 : Op A.Work) *ᵥ v) fun _ => v) := by
  classical
  have certain (a' : Option C) : proj (A.ask · = a') *ᵥ v = if a' = a then v else 0 := by
    funext p
    rw [proj_mulVec]
    split_ifs with asked same same
    exacts [rfl, sure p (asked ▸ same), (sure p (same ▸ asked)).symm, rfl]
  rw [Fintype.sum_eq_single a fun a' ne => by cases a' <;> simp only [next, certain, ite_eq_right ne, mulVec_zero, zero]]
  cases a <;> simp only [next, certain, ite_true, Option.elim, Option.map]

/-- The algorithm starts in the basis state `b`, asks `x`, applies `U` of the answer, and goes on with `step`. -/
abbrev askFirst (x : C) (b : Q × W) (U : R → Op (Q × W × Bool)) (hU : ∀ y, IsUnitary (U y)) (step : ℕ → Op (Q × W))
    (unitary : ∀ t, IsUnitary (step t)) (c : ℕ) : Q1Algorithm Q C R where
  Work := W × Bool
  queries := c + 1
  start := ket (b.1, b.2, false)
  start_isState := isState_ket _
  ask p := if p.2.2 then none else some x
  step t y := y.elim (besideFlag (step (t - 1))) U
  step_isUnitary
    | _, none => isUnitary_besideFlag (unitary _)
    | _, some y => hU y

/-- An algorithm can ask the classical question `x`, prepare a state `ψ y` from the answer, and make `c` more queries. -/
theorem exists_askFirst (x : C) (ψ : R → Ket (Q × W)) (states : ∀ y, IsState (ψ y)) (step : ℕ → Op (Q × W))
    (unitary : ∀ t, IsUnitary (step t)) (c : ℕ) (f : Q × W → Out) :
    ∃ (A : Q1Algorithm Q C R) (M : FinalMeasurement (Q × A.Work) Unit Out), A.queries = c + 1 ∧
      ∀ O reply out, mixture A O reply A.queries (M.prob · () out) =
        outcomeProb (evolve (fun t => step t * O ⊗ₖ (1 : Op W)) c *ᵥ ψ (reply x)) (f · = out) := by
  obtain ⟨b⟩ := (states 0).nonempty
  have prepare (y : R) : ∃ U : Op (Q × W × Bool), IsUnitary U ∧ U *ᵥ ket (b.1, b.2, false) = flagged (ψ y) := by
    have state : IsState (flagged (ψ y)) := (normSq_comp_equiv _ _).trans ((states y).tensor (isState_ket true))
    obtain ⟨U, mem, column⟩ :=
      exists_unitary_col_eq ((braket_eq_dotProduct _ _).symm.trans state.braket_self) (b.1, b.2, false)
    exact ⟨U, isUnitary_iff_mem.2 mem, (mulVec_ket U _).trans column⟩
  choose U hU prepares using prepare
  refine ⟨askFirst x b U hU step unitary c, readOut fun p : Q × W × Bool => f (p.1, p.2.1), rfl, fun O reply out => ?_⟩
  have run (t : ℕ) (F : Ket (Q × W × Bool) → ℝ) (zero : F 0 = 0) :
      mixture (askFirst x b U hU step unitary c) O reply (t + 1) F =
        F (flagged (evolve (fun t => step t * O ⊗ₖ (1 : Op W)) t *ᵥ ψ (reply x))) := by
    induction t generalizing F with
    | zero =>
      rw [mixture_succ, mixture_zero, evolve_zero, one_mulVec, ← prepares]
      exact sum_next_of_certain (askFirst x b U hU step unitary c) O reply 0 zero _ (some x)
        fun p other => ket_of_ne (by rintro rfl; exact other rfl)
    | succ t ih =>
      rw [mixture_succ,
        ih _ (sum_eq_zero fun _ _ => (congrArg F (next_zero (askFirst x b U hU step unitary c) O _ _ _)).trans zero),
        evolve_succ_mulVec, ← mulVec_mulVec, ← besideFlag_query]
      exact sum_next_of_certain (askFirst x b U hU step unitary c) O reply (t + 1) zero _ none (by
        rintro ⟨_, _, _ | _⟩ other
        exacts [mul_zero _, (other rfl).elim])
  have zero := measured_zero (readOut fun p : Q × W × Bool => f (p.1, p.2.1)) () out
  refine (run c ((readOut fun p : Q × W × Bool => f (p.1, p.2.1)).prob · () out) zero).trans ?_
  rw [prob_readOut]
  refine (outcomeProb_comp_equiv _ (fun p => f p.1 = out) (Equiv.prodAssoc Q W Bool).symm).trans ?_
  simpa using outcomeProb_tensor _ (ket true) (f · = out) fun _ => True

end QuantumEvenMansour.Grover
