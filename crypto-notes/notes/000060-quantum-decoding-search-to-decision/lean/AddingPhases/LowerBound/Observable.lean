import AddingPhases.Definitions.OracleAlgorithms
import AddingPhases.LowerBound.Potential
import Shared.Quantum.Queries.Basic

/-!
# A program as an observable

The mean of a function of the output is a quadratic form in the initial state. We write it as an operator, and show by induction
on the program that this operator, applied to the table of cells, keeps the invariant `Insensitive`.
-/

noncomputable section
namespace AddingPhases.LowerBound
open Complexity Matrix Finset Function Shared.Quantum
open scoped Kronecker

variable {X W Out : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {c q : ℕ}

/-- The operator whose mean in a state is the mean of `g` of the output. -/
def observable (f : X → F2) (g : Out → ℝ) : ∀ {c q}, Program X W Out c q → Op ((X × F2) × W)
  | _, _, .output y => (g y : ℂ) • 1
  | _, _, .measure K _ next => ∑ i, (K i)ᴴ * observable f g (next i) * K i
  | _, _, .classical x next => observable f g (next (f x))
  | _, _, .superposition next => (standardOracle f ⊗ₖ (1 : Op W))ᴴ * observable f g next * standardOracle f ⊗ₖ (1 : Op W)

theorem isUnitary_evaluation (f : X → F2) : IsUnitary (standardOracle f ⊗ₖ (1 : Op W)) :=
  IsIsometry.kronecker (isUnitary_standardOracle f) isUnitary_one

/-- The mean of a result that is `a` on the event `E` and `b` off it. -/
theorem braket_observable (f : X → F2) (E : Out → Prop) [DecidablePred E] (a b : ℝ) (P : Program X W Out c q)
    (ψ : Ket ((X × F2) × W)) :
    (braket ψ (observable f (fun y => if E y then a else b) P *ᵥ ψ)).re = (a - b) * P.prob f E ψ + b * normSq ψ := by
  induction P generalizing ψ with
  | output y =>
    rw [observable, Program.prob, smul_mulVec, one_mulVec, braket_smul_right, Complex.re_ofReal_mul, ← normSq_eq_re]
    split_ifs <;> ring
  | measure K complete next ih =>
    simp only [observable, Program.prob, sum_mulVec, ← mulVec_mulVec, braket_sum_right, Complex.re_sum, ← braket_mulVec_left, ih,
      sum_add_distrib, ← Finset.mul_sum, sum_normSq_kraus complete]
  | classical x next ih => rw [observable, Program.prob, ih]
  | superposition next ih =>
    simp only [observable, Program.prob, ← mulVec_mulVec, ← braket_mulVec_left, ih, (isUnitary_evaluation f).normSq_mulVec]

theorem prob_nonneg (A : OracleAlgorithm X Out c q) (f : X → F2) (E : Out → Prop) : 0 ≤ A.prob f E := by
  obtain ⟨W, ψ, state, P⟩ := A
  change 0 ≤ P.prob f E ψ
  clear state
  induction P generalizing ψ with
  | output y => rw [Program.prob]; split_ifs; exacts [normSq_nonneg _, le_rfl]
  | measure K _ next ih => exact sum_nonneg fun i _ => ih i _
  | classical x next ih => exact ih _ _
  | superposition next ih => exact ih _

theorem prob_add_prob_not (A : OracleAlgorithm X Out c q) (f : X → F2) (E : Out → Prop) :
    A.prob f E + A.prob f (¬E ·) = 1 := by
  classical
  have yes := braket_observable f E 1 0 A.program A.start
  have no := braket_observable f (¬E ·) 0 1 A.program A.start
  simp only [ite_not, A.start_isState.normSq_eq] at no
  simp only [OracleAlgorithm.prob]
  linarith

theorem prob_le_one (A : OracleAlgorithm X Out c q) (f : X → F2) (E : Out → Prop) : A.prob f E ≤ 1 := by
  linarith [prob_add_prob_not A f E, prob_nonneg A f (¬E ·)]

/-- A superposition evaluation touches only the cell of its argument. -/
theorem spares_evaluation (ρ : Bases X) (U : Finset X) :
    Spares (ρ.lift fun f => standardOracle f ⊗ₖ (1 : Op W)) fun s => U.erase s.1.1 := by
  refine ρ.spares_lift _ fun x f b => ?_
  ext ⟨⟨y, a⟩, w⟩ ⟨⟨y', a'⟩, w'⟩
  rw [proj, mul_diagonal, diagonal_mul]
  by_cases same : y = y'
  · by_cases hit : x = y'
    · simp [same, hit]
    · by_cases unread : x ∈ U <;> simp [standardOracle, basisMap_apply, same, hit, Ne.symm hit, unread]
  · simp [standardOracle, basisMap_apply, same]

/-- Every program keeps the invariant, whichever cells `U` are unread. -/
theorem insensitive {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ρ : Bases X) (g : Out → ℝ) (P : Program X W Out c q) (U : Finset X)
    (L : ℕ) : Insensitive α β (fun _ => U) L c q (ρ.lift (observable · g P)) (ρ.lift (observable · (g · ^ 2) P)) := by
  induction P generalizing U L with
  | output y => simpa only [observable, ρ.lift_smul, ρ.lift_one] using Insensitive.output hα hβ (g y)
  | measure K complete next ih =>
    simp only [observable, ρ.lift_sum, ρ.lift_mul, ρ.lift_conjTranspose]
    refine .measure hβ ?_ (fun i => ρ.spares_lift _ fun x _ _ => ?_) fun i => ih i U L
    · simp only [← ρ.lift_conjTranspose, ← ρ.lift_mul, ← ρ.lift_sum, complete, ρ.lift_one]
    · by_cases h : x ∈ U <;> simp [proj, h]
  | classical x next ih =>
    -- A classical evaluation measures the cell of `x` in the standard basis.
    let K (b : F2) (f : X → F2) : Op ((X × F2) × W) := if f x = b then 1 else 0
    have measures (B : F2 → (X → F2) → Op ((X × F2) × W)) :
        ρ.lift (fun f => B (f x) f) = ∑ b, (ρ.lift (K b))ᴴ * ρ.lift (B b) * ρ.lift (K b) := by
      simp only [← ρ.lift_conjTranspose, ← ρ.lift_mul, ← ρ.lift_sum]
      simp [K]
    simp only [observable]
    rw [measures fun b f => observable f g (next b), measures fun b f => observable f (g · ^ 2) (next b)]
    refine .read hα hβ x (.measure hβ ?_ (fun b => ρ.spares_lift _ fun y f b' => ?_) fun b => ih b (U.erase x) L)
    · simpa only [ρ.lift_one, Matrix.mul_one] using (measures fun _ _ => 1).symm
    · by_cases h : y ∈ U.erase x
      · simp [K, update_of_ne (ne_of_mem_erase h).symm]
      · simp only [proj, h, ite_false, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  | superposition next ih =>
    simp only [observable, ρ.lift_mul, ρ.lift_conjTranspose]
    refine .query hα hβ ?_ (·.1.1) (spares_evaluation ρ U) (ih U (L + 1))
    simp only [IsUnitary, IsIsometry, ← ρ.lift_conjTranspose, ← ρ.lift_mul, (isUnitary_evaluation _).conjTranspose_mul,
      ρ.lift_one]

end AddingPhases.LowerBound
