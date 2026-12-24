import PartitionRank.Taylor.Decomposition
import PartitionRank.Halving.Construction
import PartitionRank.Halving.Ranks
import PartitionRank.Halving.Defect

/-!
# Halving the analytic rank (Proposition 6.1)

One round of peeling: expand the enlarged system at a random point of the random family of zeros. As in the paper, the
`k`-linear form is read as a vector-valued map `F` in `d = k - 1` arguments.
-/

namespace PartitionRank

open Function Fintype

variable {K : Type} [Field K] [Fintype K] {d : ℕ} [NeZero d] {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Every zero of the enlarged system splits `F` (Proposition 4.2 with Lemma 6.3(a)). -/
theorem Tensor.exists_splitting (F : Tensor K d σ) {u p : Fin d → σ → K} (zero : ∀ i ≤ d, F.eval (splice i u p) = 0) :
    ∃ D : Map.Splitting F,
      (Map.prank D.main : ℝ) ≤ (2 ^ d - 1) * (jacobian (F.enlarged u) (uncurry p)).rank ∧
      Map.arank D.rem ≤ defect (Fin d) (F.enlarged u) (uncurry p) := by
  obtain ⟨D, main, rem⟩ := taylor_decomposition (Fin d) (G := F.enlarged u) (p := uncurry p)
    fun c => (F.aeval_enlarged u (uncurry p) c).trans (congrFun (zero c.1 c.1.2.le) c.2)
  obtain ⟨D', main', rem'⟩ := (F.isRestriction_derivative u p).exists_splitting D
  exact ⟨D', by simpa [Nat.cast_sub Nat.one_le_two_pow] using Nat.cast_le (α := ℝ).2 (main'.trans main), rem'.trans rem⟩

/-- Proposition 6.1 in coordinates. -/
theorem Tensor.halving (F : Tensor K d σ) (large : 4 ^ (d + 1) ^ 2 ≤ card K) :
    ∃ μ : Law (Map.Splitting F),
      (μ.ex fun D => Map.prank D.main) ≤ d * 2 ^ (d + 1) * Map.arank F ∧
      (μ.ex fun D => Map.arank D.rem) ≤ Map.arank F / 2 := by
  -- Draw a point of the random family, and split `F` there.
  obtain ⟨μ, family⟩ := exists_isFamily F large
  choose! D main rem using fun ω (hω : ω ∈ μ.support) => F.exists_splitting fun _ => family.stages_point hω
  -- It remains to bound the expected rank `s` of the Jacobian and the expected defect `t`.
  let r := Map.arank F
  let ρ := ∑ i, F.stepRank μ i
  let s := μ.ex fun ω => (jacobian (F.enlarged ω.u) (uncurry ω.p)).rank
  let t := μ.ex fun ω => defect (Fin d) (F.enlarged ω.u) (uncurry ω.p)
  suffices (2 ^ d - 1) * s ≤ d * 2 ^ (d + 1) * r ∧ t ≤ r / 2 from
    ⟨μ.map D, (μ.ex_mono_support main).trans ((μ.ex_const_mul ..).trans_le this.1),
      (μ.ex_mono_support rem).trans this.2⟩
  -- The ranks stay small, and the Jacobian is triangular.
  have ρ_le : ρ ≤ d * (2 * r) := by
    have small : (1 + tolerance d) ^ d ≤ 2 := by
      have := tolerance_small (d := d)
      exact (Real.one_add_pow_le_one_add_two_mul tolerance_nonneg (by linarith)).trans (by linarith)
    simpa using Finset.sum_le_sum (s := .univ) fun i _ => family.stepRank_le tolerance_nonneg small i
  have ρ_le_s : ρ ≤ s := (μ.ex_sum ..).ge.trans (μ.ex_mono fun ω => mod_cast F.sum_rank_system_le ω.u ω.p)
  -- So the two nonnegative terms of the key inequality add up to at most `r / 2`.
  have key : (2 ^ d - 1) * (s - ρ) + t ≤ r / 2 :=
    calc _ ≤ 2 ^ d * tolerance d * ρ := family.excess_add_defect_le
      _ ≤ 2 ^ d * tolerance d * (d * (2 * r)) :=
          mul_le_mul_of_nonneg_left ρ_le (mul_nonneg (by positivity) tolerance_nonneg)
      _ = r / 2 := by linear_combination r / 2 * tolerance_mul (d := d)
  have t_nonneg : 0 ≤ t := μ.const_le_ex_support fun ω hω => (Map.arank_nonneg _).trans (rem ω hω)
  have r_nonneg : 0 ≤ r := Map.arank_nonneg _
  have r_le : r ≤ d * r := le_mul_of_one_le_left r_nonneg (mod_cast Nat.pos_of_neZero d)
  have terms : (0 : ℝ) ≤ 2 ^ d - 1 := sub_nonneg.2 (one_le_pow₀ one_le_two)
  rw [pow_succ]
  constructor
  · linarith [mul_le_mul_of_nonneg_left ρ_le terms]
  · linarith [mul_le_mul_of_nonneg_left ρ_le_s terms]

/-- **Proposition 6.1.** Over a field with `4^(k²)` elements, a map of analytic rank `r` has a random splitting that on
average peels off `d 2^(d+1) r` products and leaves a remainder of analytic rank at most `r / 2`. -/
theorem halving {V : Fin d → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Finite (V i)]
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (large : 4 ^ (d + 1) ^ 2 ≤ card K) (F : MultilinearMap K V W) :
    ∃ μ : Law (Map.Splitting F),
      (μ.ex fun D => Map.prank D.main) ≤ d * 2 ^ (d + 1) * Map.arank F ∧
      (μ.ex fun D => Map.arank D.rem) ≤ Map.arank F / 2 := by
  obtain ⟨n, G, padded, recovered⟩ := Map.exists_tensor F
  obtain ⟨μ, main, rem⟩ := G.halving large
  choose D main_le rem_le using recovered.exists_splitting
  rw [recovered.arank_le.antisymm padded.arank_le]
  exact ⟨μ.map D, (μ.ex_mono fun _ => Nat.cast_le.2 (main_le _)).trans main, (μ.ex_mono rem_le).trans rem⟩

end PartitionRank
