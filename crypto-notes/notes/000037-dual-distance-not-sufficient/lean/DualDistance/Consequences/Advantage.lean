import DualDistance.Statements
import Shared.Complexity.Circuit.Bool
import Shared.Probability.Concentration.Binomial

/-!
# An easy family is not hard

At a noise rate below `η`, Hoeffding's inequality says that more than `η M` flips are exponentially rare. So circuits
that separate at rate `η` solve the noisy XOR problem with overwhelming advantage.
-/

namespace DualDistance
open Complexity Cryptography Filter Matrix Real Topology

/-- More than `η M` flips are exponentially rare at a smaller rate `η'`. -/
theorem pr_many_flips_le (M : ℕ) {η η' : ℝ} (h₀ : 0 ≤ η') (h : η' < η) :
    ((bernoulliBits (Fin M) η').pr fun flips => ¬ hammingNorm flips ≤ η * M) ≤ exp (-(2 * M * (η - η') ^ 2)) := by
  obtain h₁ | h₁ := le_total η' 1
  · rw [pr_bernoulli_hammingNorm h₀ h₁ fun k => ¬ k ≤ η * M, Fintype.card_fin]
    exact (Law.pr_mono _ fun k hk => by linarith [not_le.1 hk]).trans (hoeffding_binomial_upper h₀ h₁ M (by linarith))
  · refine (Law.pr_eq_zero _ fun flips => not_not.2 ?_).trans_le (exp_pos _).le
    calc (hammingNorm flips : ℝ) ≤ M := by simpa using hammingNorm_le_card_fintype (x := flips)
      _ ≤ η * M := le_mul_of_one_le_left M.cast_nonneg (by linarith)

/-- If noisy XOR is hard, then a small circuit that accepts all words with few flips also accepts many uniform words. -/
theorem System.le_pr_accepts {S : System} {η η' ε : ℝ} {size : ℕ} {test : Str S.M → Bool}
    (hard : (S.noisy η').DecisionHard size ε) (small : HasCirc test size)
    (complete : ∀ s flips, hammingNorm flips ≤ η * S.M → test (S.A *ᵥ s + flips)) :
    ((bernoulliBits (Fin S.M) η').pr fun flips => hammingNorm flips ≤ η * S.M) - ε ≤ (unif (Str S.M)).pr (test ·) := by
  have advantage := (abs_le.1 (hard (fun p => F2.ofBool (test p.2)) (small.comp_proj (by fun_prop)).ofBool)).2
  simp only [F2.ofBool_eq_one] at advantage
  have planted : ((bernoulliBits (Fin S.M) η').pr fun flips => hammingNorm flips ≤ η * S.M) ≤
      (S.noisy η').sample.pr fun p => test p.2 :=
    Law.const_le_ex (unif (Str S.N)) fun s => Law.pr_mono _ (complete s)
  have uniform : (((S.noisy η').matrix.prod (unif (Str S.M))).pr fun p => test p.2) = (unif (Str S.M)).pr (test ·) :=
    rfl
  linarith

theorem tendsto_two_rpow_neg {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun M : ℕ => (2 : ℝ) ^ (-δ * M)) atTop (𝓝 0) := by
  simp only [rpow_mul zero_le_two, rpow_natCast]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))

/-- A sum of two exponentially small errors is exponentially small. -/
theorem exists_add_lt_two_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ δ > (0 : ℝ), ∀ᶠ M : ℕ in atTop, (2 : ℝ) ^ (-a * M) + 2 ^ (-b * M) < 2 ^ (-δ * M) := by
  obtain ⟨δ, hδ, ha, hb⟩ : ∃ δ > 0, δ + δ ≤ a ∧ δ + δ ≤ b := ⟨min a b / 2, by positivity, by simp⟩
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(tendsto_two_rpow_neg hδ).eventually_lt_const one_half_pos] with M small
  have square {c : ℝ} (hc : δ + δ ≤ c) : (2 : ℝ) ^ (-c * M) < 2 ^ (-δ * M) * (1 / 2) := calc
    _ ≤ (2 : ℝ) ^ (-δ * M + -δ * M) :=
      rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_right hc M.cast_nonneg])
    _ < _ := by rw [rpow_add two_pos]; gcongr
  linarith [square ha, square hb]

/-- The circuits err only if there are too many flips, or if they accept a uniform word. -/
theorem easy_implies_broken : EasyImpliesBroken := by
  rintro S η η' ⟨test, size, polynomial, small, complete, b, hb, sound⟩ h₀ h
  have := log_pos one_lt_two
  have := sub_pos.2 h
  obtain ⟨δ, hδ, eventually⟩ := exists_add_lt_two_rpow (a := 2 * (η - η') ^ 2 / log 2) (by positivity) hb
  obtain ⟨M₀, errors⟩ := eventually_atTop.1 eventually
  refine ⟨size, polynomial, δ, hδ, M₀, fun n large hard => ?_⟩
  have base : (2 : ℝ) ^ (-(2 * (η - η') ^ 2 / log 2) * (S n).M) = exp (-(2 * (S n).M * (η - η') ^ 2)) := by
    rw [rpow_def_of_pos two_pos]
    congr 1
    field_simp
  have few := pr_many_flips_le (S n).M h₀ h
  rw [Law.pr_not] at few
  linarith [System.le_pr_accepts hard (small n) (complete n), sound n, errors _ large]

/-- An infinite family that is easy at rate `η` is not even weakly hard at any smaller rate. -/
theorem Easy.not_weaklyHard {S : ℕ → System} {η η' : ℝ} (easy : Easy S η) (grows : ∀ n, n ≤ (S n).M) (h₀ : 0 ≤ η')
    (h : η' < η) : ¬ WeaklyHard S η' := by
  intro hard
  obtain ⟨size, polynomial, δ, hδ, M₀, broken⟩ := easy_implies_broken S η η' easy h₀ h
  obtain ⟨ε, hε, hard⟩ := hard size polynomial
  have large : ∀ᶠ n in atTop, M₀ ≤ (S n).M ∧ (2 : ℝ) ^ (-δ * (S n).M) < 1 - ε :=
    (tendsto_atTop_mono grows tendsto_id).eventually
      ((eventually_ge_atTop M₀).and ((tendsto_two_rpow_neg hδ).eventually_lt_const (sub_pos.2 hε)))
  obtain ⟨n, hard, large, close⟩ := (hard.and_eventually large).exists
  exact broken n large fun D small => (hard D small).trans (by linarith)

end DualDistance
