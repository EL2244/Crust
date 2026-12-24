import Superlinear.LinearSystems.RankDegree
import Shared.Algebra.Counting.RandomMatrix

/-! # Functions of low degree cannot solve linear systems (in place of Lemma 21.4)

Let a real number `A y M` stand for a guess at the sign of the coordinate `i₀` of a solution of `M x = y`. Try the guess
on `y = M x` for a random `x`. If `M` has low rank, the guess almost never has an advantage, because `M x` does not
determine that coordinate. If `A` has low degree in `M`, then so has the square of the advantage, and by interpolation
it is small for a uniform `M` too. So `A` cannot be right on all invertible matrices. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Matrix

variable {m w : ℕ} {i₀ : Fin m} {A : Word m → Square m → ℝ}

/-- The correlation of `A (M x) M` with the coordinate `i₀` of a uniform `x`. -/
def advantage (i₀ : Fin m) (A : Word m → Square m → ℝ) (M : Square m) : ℝ :=
  (unif (Word m)).ex fun x => A (M *ᵥ x) M * bitSign (x i₀)

/-- Substituting `M x` for `y` costs one degree, for the test `M x = y`. -/
theorem rankDegreeLE_advantage (low : ∀ y, RankDegreeLE (A y) w) : RankDegreeLE (advantage i₀ A) (1 + w) := by
  refine (RankDegreeLE.sum univ (unif (Word m)).mass fun x _ =>
    RankDegreeLE.sum univ (fun _ => bitSign (x i₀)) fun y _ => (rankDegreeLE_test x y).mul (low y)).congr fun M => ?_
  rw [advantage, Law.ex_eq_sum_mass]
  refine sum_congr rfl fun x _ => congrArg _ ?_
  simp only [← mul_sum, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  exact mul_comm _ _

/-- There is no advantage if a vector in the kernel flips the coordinate. -/
theorem advantage_eq_zero {M : Square m} {v : Word m} (kernel : M *ᵥ v = 0) (flips : v i₀ = 1) :
    advantage i₀ A M = 0 := by
  have shifted := ex_unif_comp (law_add_right v) fun x => A (M *ᵥ x) M * bitSign (x i₀)
  simp only [mulVec_add, kernel, add_zero, Pi.add_apply, flips, bitSign_add, bitSign_one, mul_neg, mul_one,
    Law.ex_neg] at shifted
  rw [advantage]
  linarith

/-- So there is an advantage only if the unit vector number `i₀` is a linear combination of the words of `Z`. -/
theorem exists_combination {j : ℕ} {Y Z : Fin j → Word m} (h : advantage i₀ A (outerSum Y Z) ≠ 0) :
    ∃ c : Word j, ∑ a, c a • Z a = Pi.single i₀ 1 := by
  have kernels : LinearMap.ker (of Z).mulVecLin ≤
      LinearMap.ker (of fun _ : Unit => (Pi.single i₀ 1 : Word m)).mulVecLin := by
    intro v (hv : of Z *ᵥ v = 0)
    have kernel : outerSum Y Z *ᵥ v = 0 := by rw [outerSum, ← mulVec_mulVec, hv, mulVec_zero]
    have : v i₀ = 0 := F2.ne_one_iff.1 fun flips => h (advantage_eq_zero kernel flips)
    exact funext fun _ => (single_dotProduct v 1 i₀).trans (by simp [this])
  obtain ⟨X, hX⟩ := ker_mulVecLin_le_iff.1 kernels
  exact ⟨X (), funext fun l => by simpa [Matrix.mul_apply] using (congrFun (congrFun hX ()) l).symm⟩

/-- A fixed combination of random words is zero or uniform, so it is unlikely to be that unit vector. -/
theorem pr_combination_le {j : ℕ} (c : Word j) :
    ((unif (Fin j → Word m)).pr fun Z => ∑ a, c a • Z a = Pi.single i₀ 1) ≤ 1 / 2 ^ m := by
  by_cases zero : ∀ a, c a = 0
  · have ne : (0 : Word m) ≠ Pi.single i₀ 1 := fun e => by simpa using congrFun e i₀
    simp only [zero, zero_smul, sum_const_zero, ne, Law.pr, ite_false, Law.ex_const]
    positivity
  obtain ⟨a, ha⟩ := not_forall.1 zero
  let combine : (Fin j → Word m) →+ Word m := .mk' (fun Z => ∑ a, c a • Z a) fun _ _ => by simp [sum_add_distrib]
  have onto : Function.Surjective combine := fun z => ⟨Pi.single a z, by
    show ∑ b, c b • (Pi.single a z : Fin j → Word m) b = z
    rw [sum_eq_single_of_mem a (mem_univ _) fun b _ ne => by simp [ne]]
    simp [F2.eq_one_of_ne_zero ha]⟩
  exact (pr_eq_of_unif (law_of_surjective combine onto) _).trans_le (by simp)

/-- On a sum of `j` matrices of rank one the advantage is nearly always zero, by a union bound over the `2 ^ j`
combinations of the words. -/
theorem abs_ex_advantage_sq_le (bounded : ∀ y M, |A y M| ≤ 2) (j : ℕ) :
    |(randomOuterSum (Fin j) m).ex fun M => advantage i₀ A M ^ 2| ≤ 2 ^ j * (4 / 2 ^ m) := by
  have always (M : Square m) : |advantage i₀ A M| ≤ 2 := Law.abs_ex_le_const _ fun x => by
    rw [abs_mul, abs_bitSign, mul_one]
    exact bounded _ _
  have rarely (Y Z : Fin j → Word m) :
      |advantage i₀ A (outerSum Y Z) ^ 2| ≤ 4 * if ∃ c : Word j, ∑ a, c a • Z a = Pi.single i₀ 1 then 1 else 0 := by
    split_ifs with combination
    · grw [abs_pow, always]
      norm_num
    · simp [not_not.1 (mt (exists_combination (A := A) (Y := Y)) combination)]
  calc _ ≤ 4 * (unif (Fin j → Word m)).pr fun Z => ∃ c : Word j, ∑ a, c a • Z a = Pi.single i₀ 1 := by
        rw [ex_randomOuterSum, Law.pr_eq, ← Law.ex_const_mul]
        exact (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun Z => Law.abs_ex_le_const _ fun Y => rarely Y Z)
    _ ≤ 4 * (Fintype.card (Word j) * (1 / 2 ^ m)) :=
        mul_le_mul_of_nonneg_left (Law.pr_exists_le_card_mul_const _ pr_combination_le) (by norm_num)
    _ = _ := by simp [div_eq_mul_inv, mul_left_comm]

/-- A guess that leans toward the right answer on all invertible matrices has a large mean square advantage, because
more than a quarter of all matrices are invertible. -/
theorem le_ex_advantage_sq {γ : ℝ} (nonneg : 0 ≤ γ) (solves : ∀ M x, IsUnit M → γ ≤ A (M *ᵥ x) M * bitSign (x i₀)) :
    γ ^ 2 * (1 / 4) ≤ (unif (Square m)).ex fun M => advantage i₀ A M ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (quarter_lt_pr_isUnit (K := F2) (n := Fin m)).le (sq_nonneg γ)).trans ?_
  rw [Law.pr, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun M => ?_
  split_ifs with unit
  · rw [mul_one]
    exact pow_le_pow_left₀ nonneg (Law.const_le_ex _ fun x => solves M x unit) 2
  · rw [mul_zero]
    exact sq_nonneg _

/-- **A bounded function that leans toward the right answer on all invertible `m` by `m` systems has a degree `w` of
about `m / 5` or more.** The numbers 2 and 1/12 are those that truncating a solver will give. -/
theorem lt_of_solves (low : ∀ y, RankDegreeLE (A y) w) (bounded : ∀ y M, |A y M| ≤ 2)
    (solves : ∀ M x, IsUnit M → 1 / 12 ≤ A (M *ᵥ x) M * bitSign (x i₀)) : m < 5 * w + 18 := by
  have degree : RankDegreeLE (fun M => advantage i₀ A M ^ 2) (1 + w + (1 + w)) :=
    ((rankDegreeLE_advantage low).mul (rankDegreeLE_advantage low)).congr fun _ => sq _
  have lower := le_ex_advantage_sq (by norm_num) solves
  have upper := (abs_le.1 (degree.abs_mean_le (abs_ex_advantage_sq_le bounded))).2
  -- So `1 / 576 ≤ 100 * 25 ^ w / 2 ^ m`.
  by_contra large
  have growth : (25 : ℝ) ^ w * 2 ^ 18 ≤ 2 ^ m := calc
    (25 : ℝ) ^ w * 2 ^ 18 ≤ (2 ^ 5) ^ w * 2 ^ 18 := by gcongr; norm_num
    _ ≤ 2 ^ m := by rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have small : (5 : ℝ) ^ (1 + w + (1 + w)) * (4 / 2 ^ m) ≤ 1 / 1000 := by
    rw [show 1 + w + (1 + w) = 2 * w + 2 by omega, pow_add, pow_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) < 25 ^ w := by positivity
    norm_num at growth ⊢
    linarith
  linarith

end Superlinear.LinearSystems
