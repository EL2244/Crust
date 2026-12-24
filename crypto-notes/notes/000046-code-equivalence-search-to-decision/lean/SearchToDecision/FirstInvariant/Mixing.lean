import SearchToDecision.FirstInvariant.SpectralGap
import SearchToDecision.Invariants.Eventually

/-!
# Column operations mix

By Lemma 7.3, a constant number of random column operations halves the variance of an invariant, until it is exponentially small.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter
open Matrix hiding one_div_pow
open Fintype (card)

/-- The error term of Lemma 7.3 is exponentially small. -/
theorem ColumnGap.error_le {q count : ℝ} {e k N u : ℕ} (hq : 2 ≤ q) (few : count ≤ 2 ^ u) (he : e + u * 3 ≤ k)
    (hk : k + u * 3 ≤ N) : count * (4 * (q ^ e / q ^ k) + q ^ k / q ^ N) ≤ 5 / 2 ^ u / 2 ^ u := by
  have ratio {a b : ℕ} (h : a + u * 3 ≤ b) : q ^ a / q ^ b ≤ 1 / (2 ^ u) ^ 3 :=
    calc q ^ a / q ^ b ≤ q ^ a / q ^ (a + u * 3) := by gcongr; linarith
      _ = 1 / (q ^ u) ^ 3 := by field
      _ ≤ 1 / (2 ^ u) ^ 3 := by gcongr
  grw [few, ratio he, ratio hk]
  exact le_of_eq (by field)

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- Lemma 7.3 at a constant rate: a column operation takes away a constant share of the variance, up to an exponentially small
error. -/
theorem columnMean_contracts : ∃ gap > 0, gap ≤ 1 ∧ ∃ b > 0, ∀ᶠ X in large F A, ∀ y : X.Mat → ℝ, RowInvariant y →
    (∀ Y, |y Y| ≤ 1) → Var (columnMean y) ≤ (1 - gap) * Var y + gap / 2 ^ (X.N / b) := by
  classical
  let b := 4 * (A + 1)
  have b_pos : 0 < b := by positivity
  obtain ⟨g, few, g_ge⟩ := ((lowWeightCount_pow_le F (2 * b)).and (eventually_ge_atTop b)).exists
  have g_pos : 0 < g := by omega
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (10 * g ^ 2 : ℝ) one_lt_two
  refine ⟨1 / (2 * g ^ 2), by positivity, by grw [← show 1 ≤ g from g_pos] <;> norm_num, b, b_pos, ?_⟩
  filter_upwards [large_isLarge F A ((c + 1) * b), large_length F A (eventually_ge_atTop (2 * g))] with X hX long y rows bounded
  -- All error terms are at most `2^(-u)`, where `u` is a constant fraction of the length.
  have c_lt : c < X.N / b := (Nat.le_div_iff_mul_le b_pos).2 hX.length_ge
  have low : 4 * (A + 1) * (X.N / b) ≤ X.N := Nat.mul_div_le X.N b
  have high := Nat.lt_mul_div_succ X.N b_pos
  have weight_le : X.N / g ≤ X.N / b := by gcongr
  generalize X.N / b = u at *
  have A_pos : 0 < A := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le hX.rate_ge)
  have k_ge : 4 * u ≤ X.k := Nat.le_of_mul_le_mul_left (by nlinarith only [low, hX.rate_ge]) A_pos
  have k_le : X.k + 4 * u ≤ X.N := Nat.le_of_mul_le_mul_left (by nlinarith only [low, hX.rate_le]) A_pos
  have count_le : lowWeightCount F X.Col g ≤ 2 ^ u := (Nat.pow_le_pow_iff_left (by positivity)).1 <|
    calc lowWeightCount F X.Col g ^ (2 * b) ≤ 2 ^ X.N := few X.Col
      _ ≤ 2 ^ (u * (2 * b)) := Nat.pow_le_pow_right two_pos (by nlinarith only [high, show 1 ≤ u by omega])
      _ = (2 ^ u) ^ (2 * b) := pow_mul ..
  have error := ColumnGap.error_le (q := card F) (count := lowWeightCount F X.Col g) (e := X.N / g) (k := X.k) (N := X.N) (u := u)
    (Nat.ofNat_le_cast.2 Fintype.one_lt_card) (mod_cast count_le) (by omega) (by omega)
  have negligible : (5 / 2 ^ u : ℝ) ≤ 1 / (2 * g ^ 2) :=
    calc (5 / 2 ^ u : ℝ) ≤ 5 / (10 * g ^ 2) := by grw [hc, c_lt]; norm_num
      _ = 1 / (2 * g ^ 2) := by ring
  grw [ColumnGap.variance_columnMean_le g_pos long rows bounded, error, negligible]

/-- For some constant `d`, every `d` column operations halve the variance of an invariant, up to `N` operations in all. -/
theorem columnMean_mixes : ∃ d > 0, ∀ᶠ X in large F A, ∀ (y : X.Mat → ℝ) (B : Finset X.Col) (s : ℝ), X.Invariant y B s →
    ∀ t, d * t ≤ X.N → Var (columnMean^[d * t] y) ≤ 2 / 2 ^ t := by
  obtain ⟨gap, gap_pos, gap_le, b, b_pos, contracts⟩ := columnMean_contracts F A
  have nonneg := sub_nonneg.2 gap_le
  have vanishes := tendsto_pow_atTop_nhds_zero_of_lt_one nonneg (sub_lt_self 1 gap_pos)
  obtain ⟨d, halves, d_ge⟩ := ((vanishes.eventually_le_const one_half_pos).and (eventually_ge_atTop b)).exists
  refine ⟨d, by omega, contracts.mono fun X contracts y B s hy t ht => ?_⟩
  have t_le : t ≤ X.N / b := (Nat.le_div_iff_mul_le b_pos).2 (by grw [d_ge, mul_comm, ht])
  have error : gap / 2 ^ (X.N / b) ≤ gap / 2 ^ t := by gcongr; norm_num
  have decay (n) : Var (columnMean^[n] y) ≤ (1 - gap) ^ n + 1 / 2 ^ t := by
    induction n with
    | zero => grw [Function.iterate_zero_apply, variance_le_one _ hy.abs_le]; simp
    | succ n ih =>
      have hn := hy.iterate_columnMean n
      grw [Function.iterate_succ_apply', contracts _ hn.rows hn.abs_le, ih, error]
      exact le_of_eq (by ring)
  grw [decay, pow_mul, halves, one_div_pow]
  exact le_of_eq (by ring)

end SearchToDecision
