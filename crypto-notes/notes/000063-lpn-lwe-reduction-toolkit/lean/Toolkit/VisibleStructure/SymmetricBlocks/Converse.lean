import Toolkit.VisibleStructure.Factoring
import Toolkit.VisibleStructure.SymmetricBlocks.IdealExperiment
/-!
# The converse (Appendix B)

Given symmetric blocks `S` of side `d`, the reduction draws a uniform `n × d` matrix `X` and then a uniform `A` with
`A X = S`. With the blocks of `A` transposed, this is the ideal experiment of the forward direction. There `A` has the
density `ω`, which is at most `1` unless the equations are dependent. So `A` is nearly uniform.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix Factoring
variable {R : Type} [CommRing R] [Finite R] {n d : ℕ}

/-- Step 1. Draw `X`, and correct a uniform matrix to a solution of `A X = S`. -/
def widen (inverse : Mat R n d → Mat R d n) (S : Blocks R d d) : Law (Factors R (Bool × Fin d) (Fin d) (Fin n)) := do
  let X ← unif (Mat R n d)
  let Y ← pure (inverse X)
  let U ← unif (Blocks R d n)
  pure (U + (S - U * X) * Y, X, Y)

omit [Finite R] in
/-- Condition (B.1) is condition (8.3) for the transposed blocks. -/
theorem equations_flipBlocks (A : Blocks R d n) (X : Mat R n d) :
    equations (flipBlocks A) X = 0 ↔ BothSymmetric (A * X) := by
  simp only [equations_eq_zero, BothSymmetric, flipBlocks, block_ofBlocks, block_mul, transpose_transpose, transpose_mul]
  exact forall_congr' fun _ => eq_comm

/-- Step 2. Given `X`, the new matrix is uniform among those that satisfy (B.1). -/
theorem ex_widen {X : Mat R n d} {Y : Mat R d n} (inverse : Y * X = 1) (F : Blocks R d n → ℝ) :
    ((symmetricPair R d).ex fun S => (unif (Blocks R d n)).ex fun U => F (U + (S - U * X) * Y))
      = overSolutions (equations · X) fun A => F (flipBlocks A) := by
  let sample (coins : Blocks R d d × Blocks R d n) := flipBlocks (coins.2 + (mirror coins.1 - coins.2 * X) * Y)
  rw [← ex_sample (equations_add_left X) (equations_onto inverse) sample, symmetricPair, ex_map, ex_unif_pair]
  · rfl
  · refine fun coins => (equations_flipBlocks _ X).2 ?_
    rw [Matrix.add_mul, Matrix.mul_assoc, inverse, Matrix.mul_one, add_sub_cancel]
    exact bothSymmetric_mirror _
  · intro A solution
    have symm := (equations_flipBlocks (flipBlocks A) X).1 solution
    refine ⟨(flipBlocks A * X, flipBlocks A), fun coins => ?_⟩
    simp only [sample, Prod.fst_add, Prod.snd_add, mirror_add, symm.mirror_eq, Matrix.add_mul, add_sub_add_right_eq_sub]
    rw [add_right_comm]
    rfl

/-- The density `ω` is close to `1` on average, since it has the right mean and is rarely above `1`. -/
theorem ideal_near_uniform (F : Blocks R n d → ℝ) (bounded : ∀ A, |F A| ≤ 1) :
    |(ideal fun A _ => F A) - (unif _).ex F|
      ≤ 2 * dependence R n d + (1 - (unif (Mat R n d)).pr LeftInvertible) := by
  have mean : (unif (Mat R n d)).pr LeftInvertible = (unif (Blocks R n d)).ex weight := by
    simpa only [ideal, ex_const, mul_one, ex_ind] using ideal_eq_weight fun _ : Blocks R n d => 1
  have pointwise (A : Blocks R n d) : |weight A * F A - F A| ≤ 2 * (weight A * ind (¬ Independent A)) + (1 - weight A) := by
    rw [← sub_one_mul, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (bounded A)).trans (abs_le.2 ⟨?_, ?_⟩)
    · linarith [mul_nonneg (weight_nonneg A) (ind_nonneg (¬ Independent A))]
    · linarith [weight_le A]
  rw [dependence, ideal_eq_weight, ideal_eq_weight, mean]
  exact (abs_ex_sub_le _ pointwise).trans_eq (by rw [ex_add, ex_sub, ex_const_mul, ex_const])

/-- Symmetric blocks factor through a nearly uniform matrix with `g` more columns. -/
theorem findsFactors_converse [NeZero n] {B : Operations} [Arith B R] {ρ c g : ℕ} (res : LocalWithResidue R ρ)
    (inverts : Inverts B R c) (hn : n = d + g) :
    FindsFactors B (symmetricPair R d) (unif (Blocks R d n)) (inverseSteps n d c + 8 * (n + d + 1) ^ 3) 1
      (2 * dependence R n d + (1 - spanProbability ρ d g)) := by
  obtain ⟨inverse, finds, inverseProgram⟩ := leftInverse_program (Fin n) (Fin d) res inverts
  refine ⟨widen inverse, by unfold widen; wire [inverseProgram]; cost, fun F bounded => ?_⟩
  have isIdeal : ((symmetricPair R d).ex fun S => (widen inverse S).ex fun y => ind (IsFactoring S y) * F y.1)
      = ideal fun A _ => F (flipBlocks A) := by
    simp only [widen, IsFactoring, ex_bind', ex_pure', ind_and, finds _, mul_assoc]
    rw [ex_comm]
    simp only [ex_const_mul]
    refine ex_congr _ fun X => ind_mul_congr fun h => ?_
    rw [ex_mul_eq_overSolutions h fun A => F (flipBlocks A), ← ex_widen ((finds X).2 h)]
    simp only [Matrix.add_mul, Matrix.mul_assoc, (finds X).2 h, Matrix.mul_one, add_sub_cancel, ind_pos trivial, one_mul]
  have flip : ((unif (Blocks R n d)).ex fun A => F (flipBlocks A)) = (unif _).ex F :=
    ex_unif_equiv ⟨flipBlocks, flipBlocks, fun _ => rfl, fun _ => rfl⟩ F
  rw [isIdeal, one_mul, ← flip, ← pr_leftInvertible res hn]
  exact ideal_near_uniform _ fun _ => bounded _

end
end Toolkit.SymmetricBlocks
