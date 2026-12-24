import Shared.Quantum.Mixed.Density
import Shared.Quantum.Queries.Basic
import QuantumEvenMansour.Definitions

/-! # The output of an attacker has a probability distribution, and can be processed further -/

noncomputable section
namespace QuantumEvenMansour.Reduction
open Equiv Matrix Finset Shared.Quantum
open scoped Kronecker ComplexOrder

theorem isUnitary_oracle {n m : ℕ} (P : Fin m → Perm (Block n)) : IsUnitary (oracle P) := isUnitary_standardOracle _

/-! ## The mixed state of an algorithm with classical queries -/

section Classical
variable {Q C R : Type} [Fintype Q] [DecidableEq Q] (A : Q1Algorithm Q C R) (O : Op Q)

/-- Query number `t` and the unitary after it, given the outcome of the measurement and the answer `y` to a classical
question. -/
def next (t : ℕ) (outcome : Option C) (y : R) (v : Ket (Q × A.Work)) : Ket (Q × A.Work) :=
  match outcome with
  | none => A.step t none *ᵥ O ⊗ₖ (1 : Op A.Work) *ᵥ proj (A.ask · = none) *ᵥ v
  | some x => A.step t (some y) *ᵥ proj (A.ask · = some x) *ᵥ v

@[simp] theorem next_zero (t : ℕ) (outcome : Option C) (y : R) : next A O t outcome y 0 = 0 := by
  cases outcome <;> simp only [next, mulVec_zero]

variable [Fintype C] (reply : C → R)

/-- The sum of `F` over the branches of the state after `t` queries. -/
def mixture (t : ℕ) (F : Ket (Q × A.Work) → ℝ) : ℝ :=
  ∑ outcomes : Fin t → Option C, F (A.state O reply (List.ofFn outcomes))

theorem mixture_zero (F : Ket (Q × A.Work) → ℝ) : mixture A O reply 0 F = F A.start := by
  simp [mixture, Q1Algorithm.state]

theorem mixture_succ [Zero R] (t : ℕ) (F : Ket (Q × A.Work) → ℝ) :
    mixture A O reply (t + 1) F = mixture A O reply t fun v => ∑ a, F (next A O t a (a.elim 0 reply) v) := by
  rw [mixture, ← (Fin.consEquiv fun _ : Fin (t + 1) => Option C).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun past _ => sum_congr rfl fun a _ => congrArg F ?_
  have : List.ofFn (Fin.consEquiv (fun _ : Fin (t + 1) => Option C) (a, past)) = a :: List.ofFn past := List.ofFn_succ
  rw [this]
  cases a <;> simp only [Q1Algorithm.state, next, List.length_ofFn, Option.elim]

theorem mixture_normSq [Zero R] (hO : IsUnitary O) (t : ℕ) : mixture A O reply t normSq = 1 := by
  induction t with
  | zero => exact (mixture_zero A O reply _).trans A.start_isState
  | succ t ih =>
    have branch (a : Option C) (y v) : normSq (next A O t a y v) = outcomeProb v (A.ask · = a) := by
      cases a <;> simp only [next, IsIsometry.normSq_mulVec (A.step_isUnitary _ _), outcomeProb_eq_normSq,
        (IsIsometry.kronecker hO (isUnitary_one (ι := A.Work))).normSq_mulVec]
    simpa only [mixture_succ, branch, sum_outcomeProb] using ih

end Classical

/-! ## The final measurement -/

variable {ι Hint Hint' Out Out' : Type} [Fintype ι] [DecidableEq ι] [Fintype Out] [Fintype Out']

theorem measured_nonneg (M : FinalMeasurement ι Hint Out) (v : Ket ι) (hint : Hint) (out : Out) : 0 ≤ M.prob v hint out :=
  expectation_nonneg ((M.isPOVM hint).posSemidef out) (posSemidef_ketbra v)

theorem measured_zero (M : FinalMeasurement ι Hint Out) (hint : Hint) (out : Out) : M.prob 0 hint out = 0 := by
  simp [FinalMeasurement.prob, expectation_ketbra]

theorem sum_measured (M : FinalMeasurement ι Hint Out) (v : Ket ι) (hint : Hint) : ∑ out, M.prob v hint out = normSq v := by
  rw [normSq_eq_re, ← trace_ketbra]
  exact (M.isPOVM hint).sum_expectation _

variable {n r q : ℕ} {model : Model}

theorem prob_nonneg (A : Attacker n r q Hint Out model) (P E hint out) : 0 ≤ A.prob P E hint out := by
  cases A with
  | q1 A few M => exact sum_nonneg fun _ _ => measured_nonneg M _ _ _
  | q2 A few M => exact measured_nonneg M _ _ _
  | fullCodebook A few M => exact measured_nonneg (M E) _ _ _

theorem sum_prob (A : Attacker n r q Hint Out model) (P E hint) : ∑ out, A.prob P E hint out = 1 := by
  cases A with
  | q1 A few M =>
    refine sum_comm.trans ((sum_congr rfl fun _ _ => sum_measured M _ hint).trans ?_)
    exact mixture_normSq A _ (bothWays E) (isUnitary_oracle P) A.queries
  | q2 A few M => exact (sum_measured M _ hint).trans (A.state_isState (isUnitary_oracle _) _)
  | fullCodebook A few M => exact (sum_measured (M E) _ hint).trans ((A E).state_isState (isUnitary_oracle P) _)

variable [DecidableEq Out']

/-- Measures as `M` does on the hint `g hint`, and applies `f hint` to the outcome. -/
def process (M : FinalMeasurement ι Hint Out) (g : Hint' → Hint) (f : Hint' → Out → Out') :
    FinalMeasurement ι Hint' Out' where
  effect hint out' := ∑ out with f hint out = out', M.effect (g hint) out
  isPOVM hint :=
    ⟨fun _ => ((M.isPOVM _).isEffect_sum _).posSemidef, (Finset.sum_fiberwise _ _ _).trans (M.isPOVM (g hint)).sum_eq_one⟩

theorem prob_process (M : FinalMeasurement ι Hint Out) (g : Hint' → Hint) (f : Hint' → Out → Out') (v hint out') :
    (process M g f).prob v hint out' = ∑ out with f hint out = out', M.prob v (g hint) out :=
  expectation_sum_left _ _ _

/-- Computing a function of the output and the hint costs no queries. -/
theorem exists_processed (A : Attacker n r q Hint Out model) (g : Hint' → Hint) (f : Hint' → Out → Out') :
    ∃ B : Attacker n r q Hint' Out' model,
      ∀ P E hint out', B.prob P E hint out' = ∑ out with f hint out = out', A.prob P E (g hint) out := by
  cases A with
  | q1 A few M =>
    exact ⟨.q1 A few (process M g f), fun P E hint out' =>
      (sum_congr rfl fun _ _ => prob_process M g f _ hint out').trans sum_comm⟩
  | q2 A few M => exact ⟨.q2 A few (process M g f), fun P E => prob_process M g f _⟩
  | fullCodebook A few M => exact ⟨.fullCodebook A few fun E => process (M E) g f, fun P E => prob_process (M E) g f _⟩

end QuantumEvenMansour.Reduction
