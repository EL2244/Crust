import SumsOfProducts.Tools.Roots
import SumsOfProducts.Tools.Counting

/-!
# The numbers that join the two steps (Section 6)

The first step leaves `K` views that are shorter than the input by the factor `K ^ (1 / e)`. The tree of the second step
makes them longer by the factor `ℓ ^ C` at each level. With batches of size `m = ℓ ^ (2 C e)` it has so few levels that
this uses up only about half of the saving.

The values `ε = 1 / (88 e)` and `c = 2 C (2 e + 1)` are cruder than the paper's.
-/

namespace SumsOfProducts

open Filter

/-- The logarithm of the number of products is at most `n / t`. Here `L` stands for `ℓ ^ C`. -/
theorem exponent_le {L e m h σ t K n : ℕ} (he : 0 < e) (hL : 0 < L) (hm : m = L ^ (2 * e)) (tall : K ≤ m ^ h)
    (short : m ^ h ≤ m * K) (small : σ ^ e * K ≤ n ^ e) (polylog : 3 * L ^ 3 * m ≤ t) (root : t ^ (4 * e) ≤ K)
    (lower : K ^ 10 ≤ n) : (K ^ 2 + L * (m ^ h + m * L ^ h * σ)) * t ≤ n := by
  have m_pos : 0 < m := by rw [hm]; positivity
  have growth : (L ^ h) ^ (2 * e) = m ^ h := by rw [hm, pow_right_comm]
  generalize L ^ h = G at *
  have Lm : 3 * L * m ≤ t := polylog.trans' (by have := Nat.le_self_pow (n := 3) (by omega) L; gcongr)
  have three : 3 ≤ t := by nlinarith [Nat.mul_pos hL m_pos]
  have t_le : t ≤ K := (Nat.le_self_pow (by omega) t).trans root
  have power {k : ℕ} (hk : k ≤ 10) : K ^ k ≤ n := (Nat.pow_le_pow_right (by omega) hk).trans lower
  have grows : t ^ 2 ≤ G := (Nat.pow_le_pow_iff_left (n := 2 * e) (by omega)).1 <| by
    rw [growth, ← pow_mul, ← mul_assoc]
    exact root.trans tall
  have saving : σ * G ^ 2 ≤ L ^ 2 * n := (Nat.pow_le_pow_iff_left he.ne').1 <|
    calc (σ * G ^ 2) ^ e = σ ^ e * m ^ h := by rw [mul_pow, ← pow_mul, growth]
      _ ≤ m * (σ ^ e * K) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ short
      _ ≤ (L ^ 2 * n) ^ e := by rw [mul_pow, ← pow_mul, ← hm]; exact Nat.mul_le_mul_left _ small
  have transcripts : 3 * (K ^ 2 * t) ≤ n :=
    calc 3 * (K ^ 2 * t) ≤ K * (K ^ 2 * K) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ t_le)
      _ = K ^ 4 := by ring
      _ ≤ n := power (by omega)
  have factors : 3 * L * m ^ h * t ≤ n :=
    calc 3 * L * m ^ h * t ≤ 3 * L * (m * K) * K := by gcongr
      _ = 3 * L * m * K ^ 2 := by ring
      _ ≤ K * K ^ 2 := Nat.mul_le_mul_right _ (Lm.trans t_le)
      _ ≤ n := pow_succ' K 2 ▸ power (by omega)
  have digests : 3 * L * m * G * σ * t ≤ n := Nat.le_of_mul_le_mul_right (c := t)
    (calc 3 * L * m * G * σ * t * t = 3 * L * m * (σ * (G * t ^ 2)) := by ring
      _ ≤ 3 * L * m * (σ * (G * G)) := by gcongr
      _ ≤ 3 * L * m * (L ^ 2 * n) := Nat.mul_le_mul_left _ (pow_two G ▸ saving)
      _ = n * (3 * L ^ 3 * m) := by ring
      _ ≤ n * t := Nat.mul_le_mul_left _ polylog) (by omega)
  nlinarith

/-- Parameters for Proposition 6.4, with which the number of blocks is polylogarithmic and the total exponent is
`n ^ (1 - ε)`. -/
theorem exists_parameters {C e : ℕ} (hC : 0 < C) (he : 0 < e) {large : ℕ → Prop} (hlarge : ∀ᶠ ℓ in atTop, large ℓ) :
    ∃ c : ℕ, ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ σ, σ ^ e * tenthRoot n ≤ n ^ e →
      ∃ ℓ m h, large ℓ ∧ 2 ≤ m ∧ 1 ≤ h ∧ m ^ h ≤ 2 ^ ℓ ∧ ℓ ^ (C * h) * σ ≤ 2 ^ ℓ ∧ tenthRoot n ≤ m ^ h ∧
        (m * ℓ ^ C : ℕ) ≤ Real.logb 2 n ^ c ∧
        (tenthRoot n ^ 2 + ℓ ^ C * (m ^ h + m * ℓ ^ (C * h) * σ) : ℕ) ≤ (n : ℝ) ^ (1 - ε) := by
  obtain ⟨ℓ₀, hlarge⟩ := eventually_atTop.1 hlarge
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * (4 * e) * 11 := ⟨_, rfl⟩
  have k_pos : 0 < 1 * k := by omega
  refine ⟨2 * (C * (2 * e + 1)), 1 / (1 * k : ℕ), one_div_pos.2 (Nat.cast_pos.2 k_pos), ?_⟩
  filter_upwards [eventually_tenthRoot (eventually_exists_root (κ := 4 * e) (by omega) (eventually_ge_atTop 2)),
    eventually_log_pow_le (C * (2 * e + 4) * k), eventually_ge_atTop (2 ^ (ℓ₀ + 2))]
  rintro n ⟨⟨t, ht, -, root, K_le⟩, lower, upper⟩ polylog hn σ small
  generalize tenthRoot n = K at *
  have n_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have n_le : n ≤ t ^ k := by rw [hk, pow_mul]; exact upper.trans (Nat.pow_le_pow_left K_le 11)
  have hK : 1 < K := ht.trans ((Nat.le_self_pow (by omega) t).trans root)
  have log_large := Nat.le_log_of_pow_le (b := 2) (by omega) hn
  have square : Nat.log 2 n + 1 ≤ Nat.log 2 n ^ 2 := by nlinarith
  have bits : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by omega) n).le
  generalize hℓ : Nat.log 2 n + 1 = ℓ at *
  have hL : 3 ≤ ℓ ^ C := le_trans (by omega) (Nat.le_self_pow hC.ne' ℓ)
  obtain ⟨m, hm⟩ : ∃ m, m = (ℓ ^ C) ^ (2 * e) := ⟨_, rfl⟩
  have m_large : 1 < m := hm ▸ Nat.one_lt_pow (by omega) (by omega)
  have h_pos := Nat.clog_pos m_large hK
  have tall := Nat.le_pow_clog m_large K
  have short : m ^ Nat.clog m K ≤ m * K := (Nat.pow_clog_lt_mul m_large (by omega)).le
  generalize Nat.clog m K = h at *
  have total := exponent_le he (by omega) hm tall short small ((Nat.pow_le_pow_iff_left (n := k) (by omega)).1 <|
    calc (3 * (ℓ ^ C) ^ 3 * m) ^ k ≤ (ℓ ^ C * (ℓ ^ C) ^ 3 * m) ^ k := by gcongr
      _ = ℓ ^ (C * (2 * e + 4) * k) := by rw [hm, ← pow_succ', ← pow_add, add_comm, ← pow_mul, ← pow_mul, mul_assoc]
      _ ≤ t ^ k := polylog.trans n_le) root lower
  have terms : m ^ h + m * (ℓ ^ C) ^ h * σ ≤ 2 ^ ℓ := (Nat.le_mul_of_pos_left _ (by omega)).trans <|
    (Nat.le_add_left _ _).trans <| (Nat.le_mul_of_pos_right _ (by omega)).trans (total.trans bits)
  rw [← pow_mul] at total terms
  refine ⟨ℓ, m, h, hlarge ℓ (by omega), m_large, h_pos, by omega, ?_, tall, ?_,
    le_rpow_one_sub (by rwa [pow_one, pow_one]) n_le k_pos n_pos⟩
  · rw [mul_assoc] at terms
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans ((Nat.le_add_left _ _).trans terms)
  · have blocks : m * ℓ ^ C ≤ Nat.log 2 n ^ (2 * (C * (2 * e + 1))) := by
      rw [hm, ← pow_succ, ← pow_mul, pow_mul _ 2]
      exact Nat.pow_le_pow_left square _
    refine (Nat.cast_le.2 blocks).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.natLog_two_le_logb n) _

end SumsOfProducts
