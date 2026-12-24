import Shared.Quantum.Operators
import Shared.Quantum.Definitions.Queries
import Shared.Probability.Definitions

/-! # First facts on query algorithms

The usual oracles are unitary, so the probabilities of the outputs of an algorithm form a distribution. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker

/-- The distribution of the outcome when the state `ψ` is measured in the computational basis. -/
def IsState.law {ι : Type} [Fintype ι] {ψ : Ket ι} (h : IsState ψ) : Law ι :=
  Law.ofFinset univ (fun i => ‖ψ i‖ ^ 2) (fun _ _ => sq_nonneg _) h

theorem IsState.ex_law {ι : Type} [Fintype ι] {ψ : Ket ι} (h : IsState ψ) (f : ι → ℝ) : h.law.ex f = ∑ i, ‖ψ i‖ ^ 2 * f i := rfl

@[simp] theorem IsState.pr_law {ι : Type} [Fintype ι] {ψ : Ket ι} (h : IsState ψ) (E : ι → Prop) :
    h.law.pr E = outcomeProb ψ E := by simp [Law.pr, h.ex_law, outcomeProb]

/-! ## The oracles are unitary -/

section Oracles
variable {X Y Q R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Q] [DecidableEq Q]

theorem isUnitary_standardOracle [AddCommGroup Y] (H : X → Y) : IsUnitary (standardOracle H) :=
  isIsometry_basisMap (Function.LeftInverse.injective (g := fun p : X × Y => (p.1, p.2 - H p.1)) fun p => by simp)

theorem standardOracle_mulVec [AddCommGroup Y] (H : X → Y) (ψ : Ket (X × Y)) (p : X × Y) :
    (standardOracle H *ᵥ ψ) p = ψ (p.1, p.2 - H p.1) :=
  congrFun (basisMap_equiv_mulVec
    ⟨fun p => (p.1, p.2 + H p.1), fun p => (p.1, p.2 - H p.1), fun p => by simp, fun p => by simp⟩ ψ) p

theorem standardOracle_mul [AddCommGroup Y] (H G : X → Y) : standardOracle H * standardOracle G = standardOracle (G + H) := by
  simp only [standardOracle, basisMap_mul_basisMap, Function.comp_def, Pi.add_apply, add_assoc]

theorem isUnitary_phaseOracle (x : X → Bool) : IsUnitary (phaseOracle x) :=
  isUnitary_diagonal fun _ => by split_ifs <;> simp

theorem isUnitary_inPlaceOracle (π : Equiv.Perm X) : IsUnitary (inPlaceOracle π) := isIsometry_basisMap π.injective

theorem IsIsometry.parallel {O : Op Q} (h : IsIsometry O) (p : ℕ) : IsUnitary (parallel p O) := isIsometry_tensorPi fun _ => h

theorem IsIsometry.either [Fintype R] [DecidableEq R] {O : Op Q} {O' : Op R} (h : IsIsometry O) (h' : IsIsometry O') :
    IsUnitary (either O O') := by
  simp [IsIsometry, Quantum.either, fromBlocks_conjTranspose, fromBlocks_multiply, h.conjTranspose_mul, h'.conjTranspose_mul]

end Oracles

/-! ## The output distribution -/

namespace QueryAlgorithm
variable {Q Out : Type} [Fintype Q] [DecidableEq Q] (A : QueryAlgorithm Q Out) {O : Op Q}

@[simp] theorem state_zero (O : Op Q) : A.state O 0 = A.start := one_mulVec _

theorem state_succ (O : Op Q) (t : ℕ) : A.state O (t + 1) = A.step t *ᵥ O ⊗ₖ (1 : Op A.Work) *ᵥ A.state O t := by
  simp only [state, evolve_succ, mulVec_mulVec, Matrix.mul_assoc]

theorem state_isState (hO : IsUnitary O) (t : ℕ) : IsState (A.state O t) :=
  (isUnitary_evolve (fun s => (A.step_isUnitary s).mul (hO.kronecker isUnitary_one)) t).isState_mulVec A.start_isState

theorem prob_nonneg (O : Op Q) (E : Out → Prop) : 0 ≤ A.prob O E := outcomeProb_nonneg _ _

theorem prob_le_one (hO : IsUnitary O) (E : Out → Prop) : A.prob O E ≤ 1 := (A.state_isState hO _).outcomeProb_le_one _

theorem prob_true (hO : IsUnitary O) : A.prob O (fun _ => True) = 1 := (outcomeProb_true _).trans (A.state_isState hO _)

theorem prob_not (hO : IsUnitary O) (E : Out → Prop) : A.prob O (fun o => ¬E o) = 1 - A.prob O E :=
  (A.state_isState hO _).outcomeProb_not _

theorem prob_mono (O : Op Q) {E F : Out → Prop} (h : ∀ o, E o → F o) : A.prob O E ≤ A.prob O F :=
  outcomeProb_mono _ fun _ => h _

theorem prob_or_le (O : Op Q) (E F : Out → Prop) : A.prob O (fun o => E o ∨ F o) ≤ A.prob O E + A.prob O F :=
  outcomeProb_or_le _ _ _

/-- The distribution of the output with the oracle `O`. -/
def law (O : Op Q) (hO : IsUnitary O) : Law Out := (A.state_isState hO A.queries).law.map A.output

@[simp] theorem pr_law (hO : IsUnitary O) (E : Out → Prop) : (A.law O hO).pr E = A.prob O E :=
  (A.state_isState hO A.queries).pr_law fun z => E (A.output z)

theorem queryWeight_nonneg (O : Op Q) (S : Q → Prop) : 0 ≤ A.queryWeight O S := sum_nonneg fun _ _ => outcomeProb_nonneg _ _

/-- The query weights of the parts of a partition add up to the number of queries. -/
theorem sum_queryWeight {X : Type} [Fintype X] (hO : IsUnitary O) (f : Q → X) :
    ∑ x, A.queryWeight O (fun q => f q = x) = A.queries := by
  simp only [queryWeight]
  rw [sum_comm]
  simp [sum_outcomeProb _ fun z : Q × A.Work => f z.1, (A.state_isState hO _).normSq_eq]

end QueryAlgorithm

end Shared.Quantum
