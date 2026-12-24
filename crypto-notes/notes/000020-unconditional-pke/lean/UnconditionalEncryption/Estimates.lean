import UnconditionalEncryption.Parameters
import UnconditionalEncryption.Statements
import Shared.LinearAlgebra.Logb

/-!
# How large the parameters are

Everything is measured in powers of `p`. The ratio `n / ℓ` is about `p⁴⁰⁰`, a table has about `p⁷⁵` cells, a cell has more
than `p³²⁰` bits of look-ups, and the number of executions is exponentially large.
-/

noncomputable section
namespace UnconditionalEncryption
open Filter Real
set_option exponentiation.threshold 512

theorem ForLargeRatios.mono {P Q : ℕ → ℕ → Prop} (h : ForLargeRatios P) (imp : ∀ n ℓ, P n ℓ → Q n ℓ) : ForLargeRatios Q :=
  h.imp fun _ h n ℓ lower upper => imp n ℓ (h n ℓ lower upper)

theorem ForLargeRatios.and {P Q : ℕ → ℕ → Prop} (hP : ForLargeRatios P) (hQ : ForLargeRatios Q) :
    ForLargeRatios fun n ℓ => P n ℓ ∧ Q n ℓ :=
  let ⟨R, hP⟩ := hP
  let ⟨R', hQ⟩ := hQ
  ⟨max R R', fun n ℓ lower upper =>
    ⟨hP n ℓ ((le_max_left _ _).trans lower) upper, hQ n ℓ ((le_max_right _ _).trans lower) upper⟩⟩

theorem ForLargeRatios.of_ratio {Q : ℝ → Prop} (h : ∀ᶠ R in atTop, Q R) : ForLargeRatios fun n ℓ => Q (n / ℓ) :=
  (eventually_atTop.1 h).imp fun _ h _ _ lower _ => h _ lower

/-- The ratio `n / ℓ` is between `p⁴⁰⁰` and `(p + 1)⁴⁰⁰`, and `p⁴⁰⁰ ≤ log n`. -/
structure Regime (n ℓ p : ℕ) : Prop where
  pos : 0 < ℓ
  le : p ^ 400 * ℓ ≤ n
  lt : n < (p + 1) ^ 400 * ℓ
  two_pow_le : 2 ^ p ^ 400 ≤ n

theorem le_maxWordLength_iff {n ℓ p : ℕ} : p ≤ maxWordLength n ℓ ↔ (p : ℝ) ^ 400 ≤ n / ℓ := by
  rw [maxWordLength, Nat.le_floor_iff (by positivity), one_div,
    le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num), ← rpow_natCast]
  rfl

theorem le_maxWordLength_iff_nat {n ℓ p : ℕ} (pos : 0 < ℓ) : p ≤ maxWordLength n ℓ ↔ p ^ 400 * ℓ ≤ n := by
  rw [le_maxWordLength_iff, le_div_iff₀ (Nat.cast_pos.2 pos), ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le]

/-- What holds for all large `p` holds for all large ratios. -/
theorem ForLargeRatios.of_eventually {Q : ℕ → ℕ → ℕ → Prop} (h : ∀ᶠ p in atTop, ∀ n ℓ, Regime n ℓ p → Q n ℓ p) :
    ForLargeRatios fun n ℓ => Q n ℓ (maxWordLength n ℓ) := by
  obtain ⟨p₀, h⟩ := eventually_atTop.1 h
  refine ⟨max 1 ((p₀ : ℝ) ^ 400), fun n ℓ lower upper => ?_⟩
  obtain ⟨one_le, large⟩ := max_le_iff.1 lower
  have pos : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; norm_num at one_le)
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; norm_num at one_le))
  refine h _ (le_maxWordLength_iff.2 large) n ℓ ⟨pos, (le_maxWordLength_iff_nat pos).1 le_rfl,
    not_le.1 fun h => Nat.not_succ_le_self _ ((le_maxWordLength_iff_nat pos).2 h), ?_⟩
  have : ((maxWordLength n ℓ ^ 400 : ℕ) : ℝ) ≤ logb 2 n := by
    rw [Nat.cast_pow]
    exact (le_maxWordLength_iff.1 le_rfl).trans upper
  exact_mod_cast (le_logb_iff_pow_le one_lt_two n_pos).1 this

/-- The sizes of the tables and of the look-ups, with `k` executions, `N` cells in a table and `ν` bits in a cell. -/
structure Estimates (n ℓ p k N ν : ℕ) : Prop where
  N_le : N ≤ 2 ^ 159 * p ^ 75
  /-- The look-ups of one word length take up about a fraction `1 / log² p` of the size. -/
  lookups_le : k * N * ν * Nat.clog 2 p ^ 2 ≤ n
  lt_lookups : n < 2 * (k * N * ν * Nat.clog 2 p ^ 2)
  le_ν : p ^ 320 ≤ ν
  le_ℓ : 2 ^ p ^ 399 ≤ ℓ

theorem le_two_pow_sparsity (p : ℕ) : (2 * p) ^ 5 ≤ 2 ^ sparsity p := Nat.le_pow_clog one_lt_two _

theorem cells_le {p : ℕ} (pos : 0 < p) : 2 ^ (15 * sparsity p + 69) ≤ 2 ^ 159 * p ^ 75 := by
  have H_le : 2 ^ sparsity p ≤ 2 * (2 * p) ^ 5 :=
    calc 2 ^ sparsity p ≤ 2 ^ (Nat.log 2 ((2 * p) ^ 5) + 1) := Nat.pow_le_pow_right two_pos (Nat.clog_le_log_add_one _ _)
      _ ≤ 2 * (2 * p) ^ 5 := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
  calc 2 ^ (15 * sparsity p + 69) = (2 ^ sparsity p) ^ 15 * 2 ^ 69 := by rw [pow_add, pow_mul']
    _ ≤ (2 * (2 * p) ^ 5) ^ 15 * 2 ^ 69 := by gcongr
    _ = 2 ^ 159 * p ^ 75 := by ring

/-- The ratio is at most logarithmic, so the message is exponentially longer than `p`. -/
theorem Regime.le_ℓ {n ℓ p : ℕ} (regime : Regime n ℓ p) (large : 401 ≤ p) : 2 ^ p ^ 399 ≤ ℓ := by
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ (p * 400)) ?_ (by positivity)
  have exponents : p * 400 + p ^ 399 ≤ p ^ 400 :=
    calc p * 400 + p ^ 399 ≤ p ^ 399 * 400 + p ^ 399 := by gcongr; exact Nat.le_self_pow (by norm_num) p
      _ = p ^ 399 * 401 := by ring
      _ ≤ p ^ 399 * p := by gcongr
      _ = p ^ 400 := by ring
  calc 2 ^ (p * 400) * 2 ^ p ^ 399 ≤ 2 ^ p ^ 400 := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos exponents
    _ ≤ (p + 1) ^ 400 * ℓ := regime.two_pow_le.trans regime.lt.le
    _ ≤ 2 ^ (p * 400) * ℓ := by rw [pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _)

/-- The largest power of two up to `p` is a word length. -/
theorem Regime.isWordLength_largest {n ℓ p : ℕ} (regime : Regime n ℓ p) (large : 2 ^ 13 ≤ p) :
    IsWordLength n ℓ p (2 ^ Nat.log 2 p) := by
  have linear_le (i : ℕ) (le : 13 ≤ i) : (i + 1) * 400 ≤ 2 ^ i := by
    induction i, le using Nat.le_induction with
    | base => norm_num
    | succ i _ ih => rw [pow_succ]; linarith only [ih, i.zero_le]
  refine ⟨⟨_, rfl⟩, regime.lt.le.trans (Nat.mul_le_mul_right ℓ ?_), Nat.pow_log_le_self 2 (by omega)⟩
  calc (p + 1) ^ 400 ≤ (2 ^ (Nat.log 2 p + 1)) ^ 400 := by gcongr; exact Nat.lt_pow_succ_log_self one_lt_two p
    _ ≤ 2 ^ 2 ^ Nat.log 2 p := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right two_pos (linear_le _ (Nat.le_log_of_pow_le one_lt_two large))

theorem eventually_estimates (c₀ : ℕ) : ∀ᶠ p in atTop, ∀ n ℓ k N, Regime n ℓ p → 0 < k → k ≤ c₀ * ℓ →
    N = 2 ^ (15 * sparsity p + 69) → Estimates n ℓ p k N (bitsPerCell n p k N) := by
  filter_upwards [eventually_ge_atTop 401, eventually_ge_atTop (2 ^ 160 * c₀)] with p large larger n ℓ k N regime k_pos k_le N_eq
  have p_pos : 0 < p := by omega
  have N_le : N ≤ 2 ^ 159 * p ^ 75 := N_eq.trans_le (cells_le p_pos)
  have log_le : Nat.clog 2 p ≤ p := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have pos : 0 < k * N * Nat.clog 2 p ^ 2 :=
    Nat.mul_pos (Nat.mul_pos k_pos (N_eq ▸ Nat.two_pow_pos _)) (Nat.pow_pos (Nat.clog_pos one_lt_two (by omega)))
  have room : 2 * p ^ 320 ≤ n / (k * N * Nat.clog 2 p ^ 2) := (Nat.le_div_iff_mul_le pos).2 <|
    calc 2 * p ^ 320 * (k * N * Nat.clog 2 p ^ 2) ≤ 2 * p ^ 320 * (c₀ * ℓ * (2 ^ 159 * p ^ 75) * p ^ 2) := by gcongr
      _ = 2 ^ 160 * c₀ * 1 ^ 2 * p ^ 397 * ℓ := by ring
      _ ≤ p * p ^ 2 * p ^ 397 * ℓ := by gcongr ?_ * ?_ ^ 2 * _ * _; exact p_pos
      _ = p ^ 400 * ℓ := by ring
      _ ≤ n := regime.le
  have ν_le : bitsPerCell n p k N ≤ n / (k * N * Nat.clog 2 p ^ 2) :=
    Nat.pow_log_le_self 2 (lt_of_lt_of_le (by positivity) room).ne'
  have lt_ν : n / (k * N * Nat.clog 2 p ^ 2) < 2 * bitsPerCell n p k N :=
    (Nat.lt_pow_succ_log_self one_lt_two _).trans_eq (pow_succ' _ _)
  exact
    { N_le
      lookups_le := le_trans (le_of_eq (by ring)) ((Nat.le_div_iff_mul_le pos).1 ν_le)
      lt_lookups := ((Nat.div_lt_iff_lt_mul pos).1 lt_ν).trans_eq (by ring)
      le_ν := Nat.le_of_mul_le_mul_left (room.trans lt_ν.le) two_pos
      le_ℓ := regime.le_ℓ large }

variable {ℓ c₀ n p : ℕ} {D : Design ℓ}

theorem Design.IsStandard.N_pos (std : D.IsStandard c₀ n p) : 0 < D.protocol.N := std.protocol.N_eq ▸ Nat.two_pow_pos _

theorem Design.IsStandard.w_pos (std : D.IsStandard c₀ n p) (j : Fin D.lengths) : 0 < (D.layout j).w :=
  Nat.pos_of_isPowerOfTwo ((std.w_iff _).1 ⟨j, rfl⟩).1

theorem Design.IsStandard.le_k (std : D.IsStandard c₀ n p) (pos : 0 < ℓ) : 3 * ℓ ≤ D.k :=
  (std.resilient 1 fun h => one_ne_zero (congrFun h ⟨0, pos⟩)).trans (hammingNorm_le_card_fintype.trans (Fintype.card_fin _).le)

/-- There are about `log p` word lengths. -/
theorem Design.IsStandard.lengths_le (std : D.IsStandard c₀ n p) : D.lengths ≤ Nat.clog 2 p + 1 := by
  have exponent (j) : ∃ i : Fin (Nat.clog 2 p + 1), (D.layout j).w = 2 ^ i.val := by
    obtain ⟨⟨i, eq⟩, -, le⟩ := (std.w_iff _).1 ⟨j, rfl⟩
    exact ⟨⟨i, Nat.lt_succ_of_le ((Nat.clog_pow 2 i one_lt_two).ge.trans (Nat.clog_mono_right 2 (eq ▸ le)))⟩, eq⟩
  choose i eq using exponent
  simpa using Fintype.card_le_of_injective i fun j j' same => std.w_injective (by simp only [eq, same])

theorem Design.eventually_estimates (c₀ : ℕ) : ∀ᶠ p in atTop, ∀ n ℓ, Regime n ℓ p → ∀ D : Design ℓ, D.IsStandard c₀ n p →
    Estimates n ℓ p D.k D.protocol.N (bitsPerCell n p D.k D.protocol.N) := by
  filter_upwards [UnconditionalEncryption.eventually_estimates c₀] with p h n ℓ regime D std
  exact h n ℓ _ _ regime (by have := std.le_k regime.pos; have := regime.pos; omega) std.k_le std.protocol.N_eq

end UnconditionalEncryption
