import Toolkit.VisibleStructure.Factoring
import Toolkit.VisibleStructure.SymmetricBlocks.IdealExperiment
/-!
# The reduction to two symmetric blocks

Given `A`, the reduction draws a uniform solution `X` of the linear system, and then uniform symmetric blocks `S` with
`S X = A`. Unlike the reduction in the paper, it gives up if the equations are dependent. The bound is the same, because
the paper's bound already writes off that event.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix Factoring
open Fintype (card)
variable {B : Operations} {R : Type} [CommRing R] [Finite R] {n d ρ c : ℕ}

/-! ## Drawing `X` -/

/-- Correct a uniform `X` to a solution of the equations. If they are dependent, give up by returning zero. -/
def drawSolution (inverse : Matrix (Fin n × Fin d) (Equation d) R → Matrix (Equation d) (Fin n × Fin d) R)
    (A : Blocks R n d) : Law (Mat R n d) := do
  let N ← pure (inverse (system A))
  let X ← unif (Mat R n d)
  let correction ← pure (equations A X ᵥ* N)
  pure (if N * system A = 1 then X - of fun a b => correction (a, b) else 0)

/-- This is the ideal experiment with a part of its probability removed: the part with dependent equations. -/
theorem drawSolution_close [Nontrivial R] [NeZero d]
    {inverse : Matrix (Fin n × Fin d) (Equation d) R → Matrix (Equation d) (Fin n × Fin d) R}
    (finds : FindsLeftInverses inverse) : DrawsSolutions (drawSolution inverse) (dependence R n d) := by
  intro f bounded
  rw [dependence, ideal_eq_weight, ideal_eq]
  refine abs_ex_sub_le _ fun A => ?_
  simp only [drawSolution, ex_bind', ex_pure']
  by_cases independent : Independent A
  · have found := (finds _).2 independent
    simp only [ite_eq_left found]
    rw [ex_corrected (equations_add_right A) _ (solves_system found) fun X => ind (LeftInvertible X) * f A X, sub_self,
      abs_zero]
    exact mul_nonneg (weight_nonneg A) (ind_nonneg _)
  · simp only [ite_eq_right (mt (finds _).1 independent), ind_neg not_leftInvertible_zero, zero_mul, ex_const]
    rw [zero_sub, abs_neg, ind_pos independent, mul_one]
    exact abs_le_weight A (bounded A)

/-! ## Drawing `S` -/

/-- Draw `X`, and correct uniform symmetric blocks `S` so that `S X = A`. -/
def drawFactors (draw : Blocks R n d → Law (Mat R n d)) (inverse : Mat R n d → Mat R d n) (A : Blocks R n d) :
    Law (Factors R (Bool × Fin n) (Fin d) (Fin n)) := do
  let X ← draw A
  let Y ← pure (inverse X)
  let S ← symmetricPair R n
  pure (S + extend X Y (A - S * X), X, Y)

/-- If `A = S' X` comes from the ideal experiment, then the correction succeeds, and the corrected blocks are uniform. -/
theorem ex_extend {X : Mat R n d} {Y : Mat R d n} (inverse : Y * X = 1) (F : Blocks R n n → ℝ) :
    ((symmetricPair R n).ex fun S' => (symmetricPair R n).ex fun S =>
        ind ((S + extend X Y (S' * X - S * X)) * X = S' * X) * F (S + extend X Y (S' * X - S * X)))
      = (symmetricPair R n).ex F := by
  -- Write `S' = D + S`. The correction depends only on `D`, and `S` masks it.
  rw [ex_comm, ex_symmetricPair_congr fun S symm => (symm.ex_add _).symm, ex_comm]
  refine (ex_symmetricPair_congr fun D symm => ?_).trans (ex_const _ _)
  obtain ⟨masked, product⟩ := extend_spec inverse (symm.equations_mul X)
  simp only [Matrix.add_mul, add_sub_cancel_right, product, ind_pos (add_comm _ _), one_mul, masked.ex_add]

/-- In the ideal experiment, left-invertibility of `X` is independent of `S`. So it only scales the distribution of `S`. -/
theorem DrawsSolutions.factorsInto {draw : Blocks R n d → Law (Mat R n d)} {δ : ℝ}
    (close : DrawsSolutions draw δ) {inverse : Mat R n d → Mat R d n} (finds : FindsLeftInverses inverse) :
    FactorsInto (drawFactors draw inverse) (unif _) (symmetricPair R n) ((unif (Mat R n d)).pr LeftInvertible) δ := by
  intro F bounded
  let f (A : Blocks R n d) (X : Mat R n d) := (symmetricPair R n).ex fun S =>
    ind ((S + extend X (inverse X) (A - S * X)) * X = A) * F (S + extend X (inverse X) (A - S * X))
  have inIdeal : ideal f = (unif (Mat R n d)).pr LeftInvertible * (symmetricPair R n).ex F := by
    rw [← ex_ind, ← ex_mul_const]
    exact ex_congr _ fun X => ind_mul_congr fun h => ex_extend ((finds X).2 h) F
  have near := close f fun _ _ => abs_ex_le_const _ fun _ => abs_ind_mul_le_one (bounded _)
  rw [inIdeal] at near
  simpa only [drawFactors, IsFactoring, ex_bind', ex_pure', ind_and, finds _, mul_assoc, ex_const_mul, f] using near

/-! ## The steps -/

variable [Arith B R]

variable (B R n d) in
theorem equations_program :
    Computes B (fun x : Blocks R n d × Mat R n d => equations x.1 x.2) (4 * (n + d + 1) ^ 3) := by
  have differences : Computes B (asymmetry : (Bool → Mat R d d) → _) (2 * (d * d)) :=
    (Computes.array (c := 1) fun _ => Computes.sub (c := 0) (d := 0) Computes.id.get.entry Computes.id.get.entry).le
      (by have := card_equation d; omega)
  unfold equations; wire [differences, block_program R n d B]; cost

variable (B R n d) in
theorem extend_program :
    Computes B (fun x : Mat R n d × Mat R d n × Blocks R n d => extend x.1 x.2.1 x.2.2)
      (8 * (n + d + 1) ^ 3) := by
  unfold extend; wire [ofBlocks_program R n n B, block_program R n d B]; cost

variable (res : LocalWithResidue R ρ) (inverts : Inverts B R c)
include res inverts

/-- Solving about `n²` equations in about `n²` unknowns takes about `n⁶` steps. -/
theorem drawSolution_program [NeZero d] (narrow : d ≤ n) :
    ∃ draw : Blocks R n d → Law (Mat R n d),
      Program B draw (100 * (n + 1) ^ 4 * (n ^ 2 + c + 2)) ∧ DrawsSolutions draw (dependence R n d) := by
  have := res.nontrivial
  have : NeZero n := ⟨by have := NeZero.pos d; omega⟩
  obtain ⟨inverse, finds, inverseProgram⟩ := leftInverse_program (Fin n × Fin d) (Equation d) res inverts
  refine ⟨drawSolution inverse, ?_, drawSolution_close finds⟩
  have few : card (Equation d) ≤ n * n := by have := card_equation d; have := Nat.mul_le_mul narrow narrow; omega
  have coefficients : Computes B (system : Blocks R n d → _) (n * d * (4 * card (Equation d) + 1)) := by
    unfold system; wire; simp only [Nat.zero_max]; generalize card (Equation d) = E; cost
  have program : Program B (drawSolution inverse)
      (20 * (n * d + card (Equation d) + 1) ^ 2 * (card (Equation d) + c + 2) + 8 * (n + d + 1) ^ 3) := by
    unfold drawSolution
    wire [inverseProgram, coefficients, equations_program B R n d,
      compare_program (B := B) (R := R) (m := Equation d) (d := Equation d)]
    simp only [inverseSteps, cells_matrix]
    generalize card (Equation d) = E; cost
  refine program.le (le_trans (b := 20 * (n * n + n * n + 1) ^ 2 * (n * n + c + 2) + 8 * (n + n + 1) ^ 3) ?_ ?_)
  · gcongr
  · ring_nf; omega

/-- Any program that draws the solutions `X` gives a program that factors `A`. -/
theorem DrawsSolutions.findsFactors [NeZero n] {draw : Blocks R n d → Law (Mat R n d)} {δ : ℝ} {g steps : ℕ}
    (close : DrawsSolutions draw δ) (program : Program B draw steps) (hn : n = d + g) :
    FindsFactors B (unif (Blocks R n d)) (symmetricPair R n) (steps + inverseSteps n d c + 20 * (n + d + 1) ^ 3)
      (spanProbability ρ d g) δ := by
  obtain ⟨inverse, finds, inverseProgram⟩ := leftInverse_program (Fin n) (Fin d) res inverts
  refine ⟨drawFactors draw inverse, ?_, pr_leftInvertible res hn ▸ close.factorsInto finds⟩
  unfold drawFactors; wire [program, inverseProgram, symmetricPair_program R n B, extend_program B R n d]; cost

end
end Toolkit.SymmetricBlocks
