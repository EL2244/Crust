import PermutedCodes.Algorithm.AsListTest
import PermutedCodes.Tower.Codes
import Shared.LinearAlgebra.GrowthTactic

/-!
# The counterexample over `F₆₄` (Section 7)

The codes have length `56 J` and degree `17 J`. The test reads `T = ⌈7 log₂ N⌉` rows, allows errors in 1% of a column, and
interpolates with degree `2 T` and multiplicity `T`. Three estimates make it work: 80% of the true points force the rest,
a list has at most `64! · 1.103 ^ T` candidates, and one candidate's share of the dimension is at most `(2 / 3) ^ T`.
-/

noncomputable section

namespace PermutedCodes

open Complexity Finset Filter Topology ListTest

variable {K : Type} [Field K] [Fintype K] {N Q T : ℕ} {C : LinearCode K (Fin N)}

namespace F64

/-- (7.2) Along the curve, the polynomials and their derivatives have more zeros than poles. -/
theorem forces (hC : IsTowerCode 8 C) (hN : 10 ≤ N) (hT : 0 < T) {c : Fin T → Fin N → K} (hc : ∀ t, c t ∈ C) :
    Forces (polys K T (2 * T)) T (2 * T / 64 + 1) c (N - 1 / 10 * N - 1) := fun Ψ hΨ S hS zeros => by
  obtain ⟨J, X, length, effective, degree, code⟩ := hC.exists_curve
  refine X.vanishes_along_of_effective effective (fun t => code.subset (hc t)) hΨ S zeros ?_
  replace degree : 56 * deg X.G ≤ 17 * N := by omega
  have points : (4 * N : ℤ) ≤ 5 * #S := by
    have : (10 : ℝ) ≤ N := mod_cast hN
    exact_mod_cast (by linarith : (4 * N : ℝ) ≤ 5 * #S)
  have order : (31 * T : ℤ) ≤ 32 * (T - (2 * T / 64 + 1 : ℕ) + 1) := by omega
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith [mul_le_mul order points (by omega) (by omega), mul_le_mul_of_nonneg_left degree (Int.natCast_nonneg T),
    mul_pos (show (0 : ℤ) < T by omega) (show (0 : ℤ) < N by omega)]

/-- The length of a list. -/
theorem lists (hK : Fintype.card K = 64) : #(guesses K T 100) ≤ (Fintype.card K).factorial * (1103 / 1000 : ℝ) ^ T := by
  have := card_errors_le K (Fin T) 100 (s := 1092 / 1000) (ξ := 1103 / 1000) (by norm_num) (by rw [hK]; norm_num)
  rw [Fintype.card_fin] at this
  rw [card_guesses, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

/-- (7.3) There are few common zeros. -/
theorem fewZeros (hK : Fintype.card K = 64) (hT : 0 < T) :
    FewZeros (polys K T (2 * T)) T (2 * T / 64 + 1) ((T * Real.log (Fintype.card K) + 1) * (2 / 3) ^ T) :=
  (fewZeros_polys T (by rw [hK]; omega)).mono <|
    mul_le_mul_of_nonneg_left (share_le hT (by omega) (by push_cast; linarith)) (by positivity)

/-- The chances of a wrong answer in the structured and in the uniform case. -/
def error (q T : ℕ) : ℝ := 110000 / T + q.factorial ^ 2 * (T * Real.log q + 1) * (9 / 10) ^ T

theorem tendsto_error (q : ℕ) (hq : 1 < q) : Tendsto (error q) atTop (𝓝 0) := by
  have factorial : (0 : ℝ) < q.factorial ^ 2 := pow_pos (Nat.cast_pos.2 q.factorial_pos) 2
  have log : 0 < Real.log q := Real.log_pos (mod_cast hq)
  unfold error
  generalize (q.factorial : ℝ) ^ 2 = c, Real.log q = L at *
  growth

/-- The advantage of the test on the codes of Proposition 7.1 with `ℓ = 8`. -/
theorem advantage (hK : Fintype.card K = 64) (hC : IsTowerCode 8 C) (hN : 10 ≤ N) (hQ : 7 * Real.logb 2 N ≤ Q) :
    1 - error (Fintype.card K) (height 7 N) ≤ Adv (Algorithm.test K) (permutedCode C (1 / 200) Q) := by
  refine le_adv_permutedCode fun σ π c hc => ?_
  have hT : 0 < height 7 N := height_pos (by norm_num) (by omega)
  have columns : N ≤ (1105 / 1000 : ℝ) ^ height 7 N := le_pow_height (by norm_num) (by norm_num) N
  have bound := le_adv (A := Algorithm.test K) (η := 1 / 200) (fun Y => by simp [Algorithm.test_eq hK, test, hK, two_mul])
    (height_le (mod_cast hQ)) (forces hC hN hT fun t => hc _) (fewZeros hK hT)
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.factorial_pos _)) (one_le_pow₀ (by norm_num))) (lists hK)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ π
  generalize height 7 N = T at *
  -- (columns) × (length of a list)² × (share of a candidate) is exponentially small.
  have product : N * ((1103 / 1000) ^ T * (1103 / 1000) ^ T * (2 / 3) ^ T) ≤ (9 / 10 : ℝ) ^ T := by
    refine (mul_le_mul_of_nonneg_right columns (by positivity)).trans ?_
    simp only [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) T
  have := mul_le_mul_of_nonneg_left product
    (by positivity : 0 ≤ (Fintype.card K).factorial ^ 2 * (T * Real.log (Fintype.card K) + 1))
  rw [show (1 + 1 / (1 / 10)) * (((100 : ℕ) : ℝ) ^ 2 / T) = 110000 / T by push_cast; ring] at bound
  rw [error]
  linarith

/-- The lengths and dual distances of those codes. -/
theorem exists_codes [Coded K] (hK : Fintype.card K = 64) : ∃ C : CodeFamily K, C.Explicit ∧
    (∀ n ≥ 1, 56 * n ≤ C.N n ∧ C.N n ≤ 448 * n ∧ (C.N n / 56 : ℕ) < dualDistance (C.code n)) ∧
    ∀ n, IsTowerCode 8 (C.code n) := by
  obtain ⟨C, explicit, tower, size⟩ := Tower.exists_family (K := K) (ℓ := 8) ⟨⟨3, le_rfl, rfl⟩, hK⟩
  refine ⟨C, explicit, fun n hn => ?_, tower⟩
  obtain ⟨J, lower, upper, length, distance⟩ := size n
  exact ⟨by omega, by omega, (show J = C.N n / 56 by omega) ▸ distance⟩

theorem isAGCode (hC : IsTowerCode 8 C) : IsAGCode (17 / 56) C := by
  obtain ⟨J, X, length, -, degree, code⟩ := hC.exists_curve
  have : (56 * deg X.G : ℝ) ≤ 17 * N := mod_cast (by omega : 56 * deg X.G ≤ 17 * N)
  exact ⟨X, by linarith, code.subset⟩

end F64

theorem tendsto_length {N : ℕ → ℕ} {a : ℕ} (ha : 0 < a) (h : ∀ n ≥ 1, a * n ≤ N n) : Tendsto N atTop atTop :=
  tendsto_atTop_atTop.2 fun m => ⟨m + 1, fun n hn => by linarith [h n (by omega), Nat.le_mul_of_pos_left n ha]⟩

/-- **Theorem 1.3.** -/
theorem counterexample : Counterexample := fun K _ _ _ hK => by
  obtain ⟨C, explicit, parameters, tower⟩ := F64.exists_codes hK
  refine ⟨C, explicit, Algorithm.test_eq hK ▸ polyTime_test .., fun n => F64.isAGCode (tower n), parameters, fun Q hQ => ?_⟩
  have long := tendsto_length (by norm_num) fun n hn => (parameters n hn).1
  have tall := (tendsto_height (k := 7) (by norm_num)).comp long
  refine tendsto_adv ((F64.tendsto_error (Fintype.card K) Fintype.one_lt_card).comp tall) ?_
  filter_upwards [hQ, long.eventually_ge_atTop 10] with n hQ hN
  exact F64.advantage hK (tower n) hN hQ

/-- A family like that of Theorem 1.3 refutes the conjecture. -/
theorem not_conjecture [Coded K] {C : CodeFamily K} {A : Test K} {a a' k : ℕ} {η : ℝ} (explicit : C.Explicit)
    (fast : PolyTime A) (ha : 0 < a)
    (parameters : ∀ n ≥ 1, a * n ≤ C.N n ∧ C.N n ≤ a' * n ∧ (C.N n / a : ℕ) < dualDistance (C.code n))
    (recognizes : ∀ Q : ℕ → ℕ, (∀ᶠ n in atTop, k * Real.logb 2 (C.N n) ≤ Q n) →
      Tendsto (fun n => Adv A (permutedCode (C.code n) η (Q n))) atTop (𝓝 1)) : ¬ PermutedCodesConjecture K η := by
  refine fun conjecture => not_negligible (recognizes (· ^ 2) ?_) (conjecture C explicit (fun n => ?_) 2 A fast)
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (k * a')] with n one large
    have : k * C.N n ≤ n ^ 2 := by linarith [Nat.mul_le_mul_left k (parameters n one).2.1, Nat.mul_le_mul_right n large]
    exact (mul_le_mul_of_nonneg_left (Real.logb_two_le_self (Nat.cast_nonneg _)) k.cast_nonneg).trans (mod_cast this)
  · obtain rfl | pos := n.eq_zero_or_pos
    · simp
    obtain ⟨lower, -, distance⟩ := parameters n pos
    exact le_trans (mod_cast (Nat.le_div_iff_mul_le ha).2 (mul_comm a n ▸ lower)) distance.le

end PermutedCodes
