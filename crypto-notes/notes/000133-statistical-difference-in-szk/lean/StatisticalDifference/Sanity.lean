import StatisticalDifference.BlackBox.Polarization
import StatisticalDifference.BlackBox.Reduction
import StatisticalDifference.Constant
import StatisticalDifference.Idea.Pairs
import StatisticalDifference.Laconic
import StatisticalDifference.Oracle
import StatisticalDifference.Oracle.Sanity

/-!
# The hypotheses can be met

Computable thresholds occur on both sides of the dichotomy, and the lower bounds speak of reductions that exist. Statistical
Difference has instances of both kinds and a laconic proof, and some problem has neither that nor a place in SZK. Other tests of
the definitions are in `Idea/Pairs` (the mutual informations of Table 1), `Exponent` (the size of `R`), `Oracle/Sanity`
(with the empty oracle, the relativized class is SZK) and `Oracle/Plain` (ordinary circuits as circuits with oracle gates).
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Filter

namespace Thresholds

theorem aroundHalf_gap (d : ℕ) : ((aroundHalf d).α - (aroundHalf d).β : ℝ) = 2 / (d + 4) := by
  simp only [cast_aroundHalf]
  ring

theorem aroundHalf_R (d : ℕ) :
    (d + 4 : ℝ) / 32 ≤ R (aroundHalf d).α (aroundHalf d).β ∧ R (aroundHalf d).α (aroundHalf d).β ≤ (d + 4) / 2 := by
  have gap : ((aroundHalf d).β : ℝ) < (aroundHalf d).α := Rat.cast_lt.2 (aroundHalf d).gap
  have small : (1 : ℝ) / (d + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left d.cast_nonneg)
  have low := le_R (δ := 1 / 4) (by norm_num) (by linarith [(cast_aroundHalf d).2]) gap (by linarith [(cast_aroundHalf d).1])
  have high := R_le_inv_gap (Rat.cast_nonneg.2 (aroundHalf d).nonneg) gap
  rw [aroundHalf_gap, div_div_eq_mul_div] at low high
  constructor <;> linarith

end Thresholds

open Thresholds

/-- The thresholds `1/2 ± 1 / (log n + 4)` satisfy all the hypotheses of Corollary 5.3. -/
theorem logarithmic_thresholds :
    let t (n : ℕ) := aroundHalf (Nat.log 2 n)
    PolyTime t ∧ NoticeableGap (fun n => (t n).α) (fun n => (t n).β) ∧ Logarithmic fun n => R (t n).α (t n).β := by
  have small : ∀ᶠ n : ℕ in atTop, ((Nat.log 2 n : ℝ) + 4) / 2 ≤ 1 * Real.logb 2 n := by growth
  refine ⟨by polytime, ⟨1, ?_⟩,
    (logarithmic_mul_logb 1).of_le (fun _ => Thresholds.R_nonneg _) (small.mono fun n => (aroundHalf_R _).2.trans)⟩
  simp only [aroundHalf_gap]
  growth

/-- The thresholds `1/2 ± 1 / (n + 4)` fall on the other side of the dichotomy. -/
theorem linear_thresholds :
    PolyTime aroundHalf ∧ NoticeableGap (fun n => (aroundHalf n).α) (fun n => (aroundHalf n).β) ∧
      ¬Logarithmic fun n => R (aroundHalf n).α (aroundHalf n).β := by
  refine ⟨by polytime, ⟨2, ?_⟩, fun logarithmic => ?_⟩
  · simp only [aroundHalf_gap]
    growth
  · obtain ⟨c, small⟩ := logarithmic.exists_le
    obtain ⟨n, small, large⟩ := (small.and (by growth : ∀ᶠ n : ℕ in atTop, c * Real.logb 2 n < ((n : ℝ) + 4) / 32)).exists
    exact not_le.2 large ((aroundHalf_R n).1.trans small)

/-- For any thresholds and all large `m`, some reduction meets all the hypotheses of Theorem 7.2. -/
theorem lower_bound_applies (t : Thresholds) : ∀ᶠ m : ℕ in atTop, ∃ q ℓ : ℕ,
    1 / (2 : ℝ) ^ (m / 16 : ℝ) ≤ t.α - t.β ∧ (ℓ : ℝ) ≤ 2 ^ (m / 16 : ℝ) ∧ HasBlackBoxReduction t.α t.β m q ℓ := by
  obtain ⟨c, reduction⟩ := black_box_reduction
  have large (q : ℕ) (γ : ℝ) (pos : 0 < γ) :
      ∀ᶠ m : ℕ in atTop, 1 / (2 : ℝ) ^ (m / 16 : ℝ) ≤ γ ∧ ((q * (m + 1) : ℕ) : ℝ) ≤ 2 ^ (m / 16 : ℝ) := by growth
  exact (large ((t.cost + 1) ^ c) _ (sub_pos.2 (Rat.cast_lt.2 t.gap))).mono fun m h => ⟨_, _, h.1, h.2, reduction t m⟩

/-- So does some polarization. -/
theorem polarization_lower_bound_applies (t : Thresholds) : ∀ᶠ m : ℕ in atTop, ∃ q ℓ : ℕ,
    1 / (2 : ℝ) ^ (m / 16 : ℝ) ≤ t.α - t.β ∧ (ℓ : ℝ) ≤ 2 ^ (m / 16 : ℝ) ∧ HasBlackBoxPolarization t.α t.β (1 / 3) m q ℓ := by
  obtain ⟨c, polarization⟩ := black_box_polarization
  have large (a : ℕ) (γ : ℝ) (pos : 0 < γ) :
      ∀ᶠ m : ℕ in atTop, 1 / (2 : ℝ) ^ (m / 16 : ℝ) ≤ γ ∧ (((a + m + 2 + 1) ^ c : ℕ) : ℝ) ≤ 2 ^ (m / 16 : ℝ) := by growth
  refine (large t.cost _ (sub_pos.2 (Rat.cast_lt.2 t.gap))).mono fun m h => ?_
  obtain ⟨D₀, D₁, polarized⟩ := polarization t m 2
  exact ⟨_, _, h.1, h.2, D₀, D₁, fun C => ⟨fun far => le_trans (by norm_num) ((polarized C).1 far),
    fun near => ((polarized C).2 near).trans (by norm_num)⟩⟩

/-- An oblivious transformation learns nothing about the distributions except through its samples. -/
theorem not_hasObliviousReduction_zero {α β : ℝ} (nonneg : 0 ≤ β) (le_one : α ≤ 1) : ¬HasObliviousReduction α β 0 := by
  rintro ⟨X, Y, decides⟩
  have blind (Z : Oblivious 0) : Z.output (coinPair 1) = Z.output (coinPair 0) := by
    have same (b : Fin 0 → F2) : (fun i => coinPair 1 (b i)) = fun i => coinPair 0 (b i) := funext (·.elim0)
    simp only [Oblivious.output, same]
  have far := (decides _ (coinPair 1)).1 (le_one.trans (statDist_coinPair zero_le_one le_rfl).ge)
  have near := (decides _ (coinPair 0)).2 ((statDist_coinPair le_rfl zero_le_one).trans_le nonneg)
  rw [blind, blind] at far
  linarith

/-- Every pair of functions is an instance of Statistical Difference, with its own distance. -/
theorem FunctionPair.exists_circuitPair {m : ℕ} (C : FunctionPair m) : ∃ D : CircuitPair, D.distance = C.distance :=
  let ⟨circuit, run⟩ := exists_circuits fun b r => C (b, r)
  ⟨⟨m, m, circuit⟩, congrArg (fun F : F2 → Str m → Str m => statDist (law (F 0)) (law (F 1))) run⟩

/-- The problem has yes-instances and no-instances. -/
theorem statisticalDifference_nonempty {α β : ℝ} (gap : β < α) (nonneg : 0 ≤ β) (le_one : α ≤ 1) :
    (statisticalDifference α β gap).yes.Nonempty ∧ (statisticalDifference α β gap).no.Nonempty := by
  let disjoint : FunctionPair 1 := fun z _ => z.1
  let equal : FunctionPair 1 := fun _ _ => 0
  have far : 1 ≤ disjoint.distance := le_trans (by simp [FunctionPair.output, disjoint, Law.pr_pure])
    (close_statDist (disjoint.output 0) (disjoint.output 1) (· 0 = 0))
  have near : equal.distance = 0 := statDist_eq_zero_iff.2 rfl
  obtain ⟨C, hC⟩ := disjoint.exists_circuitPair
  obtain ⟨D, hD⟩ := equal.exists_circuitPair
  exact ⟨⟨C, (le_one.trans far).trans hC.ge⟩, D, (hD.trans near).trans_le nonneg⟩

/-- It meets the hypothesis of Theorem 4.1. -/
theorem hasLaconicProof_statisticalDifference {α β : ℝ} (gap : β < α) :
    ∃ k, HasLaconicProof (statisticalDifference α β gap) k (2 / 3) (1 / 3) :=
  (laconic_characterization _ _).1 (constant_thresholds α β gap)

/-- Some problem is not in SZK, and has no proof with a reply of constant length and a margin. -/
theorem exists_not_inSZK : ∃ A : PromiseProblem (OracleCircuitPair × ℕ),
    ¬A.InSZK ∧ ∀ (k : ℕ) (α β : ℝ), β < α → ¬HasLaconicProof A k α β := by
  obtain ⟨-, noticeable, unbounded⟩ := linear_thresholds
  obtain ⟨O, outside⟩ := oracle_separation _ _ (fun n => Rat.cast_lt.2 (aroundHalf n).gap)
    (fun n => (aroundHalf n).cast_bounds.imp_right And.right) noticeable unbounded
  exact ⟨_, fun h => outside (inSZKWith_of_inSZK h),
    fun k α β gap h => outside (inSZKWith_of_inSZK (laconic_proofs _ _ k α β gap h))⟩

end StatisticalDifference
