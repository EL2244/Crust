import DecodingToLWE.Attackers
import DecodingToLWE.Statements
import DecodingToLWE.Translation.Assumptions
import Shared.LinearAlgebra.Logb

/-! # From the paper's assumptions to their working forms

All-Weights and Polylog-Decoding are stated for circuits, with real exponents. Here they are turned into statements for programs
with integer exponents. The inequality κ (2 α - 1) > 1 is strict, so there is room to round the exponents to fractions. -/

noncomputable section
namespace DecodingToLWE
open Classical Filter
open Cryptography (syndromeDecoding fixedWeight)
variable {𝒜 : Attackers}

/-- Decoding at length `2 n` is as hard for programs as it is for circuits, up to a fixed power. -/
theorem decoding_for_programs {n t K S : ℕ} (two : 2 ≤ K) (small : n ≤ K) (le : K ^ 1000 ≤ S)
    (h : 𝒜.Unpredictable (halfRateDecoding (2 * n) t) S (1 / S)) :
    letI := 𝒜.subroutines; ProgramHard (decoding n t).adv K := by
  let _ := 𝒜.subroutines
  rw [show 1000 = 10 * 100 from rfl, pow_mul] at le
  unfold halfRateDecoding at h
  rw [show 2 * n / 2 = n by omega] at h
  have hard := 𝒜.programHard_of_unpredictable (K := K ^ 10) (UnarySize.f2.samples _ _) (UnarySize.f2.array _) (by poly)
    (by poly) (by poly) (h.mono le (one_div_nat_le (by positivity) le))
  have same : (decoding n t).adv = (finding (syndromeDecoding n (fixedWeight (2 * n) t))).adv := funext fun A => by
    simp only [Search.adv, noisySearch, ex_bind, ex_pure, add_zero]
    rfl
  rw [same]
  exact hard.mono (by omega) (by poly)

/-- All-Weights, with the exponent 1 / (e + 2), gives fewer errors than the `e`-th root of the length. -/
theorem allWeights_for_programs (h : AllWeights 𝒜) : @FewErrorsForPrograms 𝒜.subroutines := fun e a => by
  let _ := 𝒜.subroutines
  have two : (2 : ℝ) ≤ (e + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 e
  obtain ⟨N₀, hard⟩ := eventually_atTop.1
    (h ((e + 2 : ℕ) : ℝ)⁻¹ ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩ ((a + 1) * 1000))
  obtain ⟨z₀, grows⟩ := eventually_atTop.1 (Large.succ_pow e)
  filter_upwards [eventually_ge_atTop (N₀ + (z₀ + 2) ^ (e + 2) + 2)] with n large
  replace hard := hard (2 * n) (by omega)
  beta_reduce at hard
  have root := Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) (2 * n)) (n := e + 2) (by omega)
  have nonneg := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (2 * n)) ((e + 2 : ℕ) : ℝ)⁻¹
  generalize ((2 * n : ℕ) : ℝ) ^ ((e + 2 : ℕ) : ℝ)⁻¹ = x at *
  -- The number of errors is `z + 1`, where `z` is just below the root `x`.
  have above : 2 * n ≤ ⌈x⌉₊ ^ (e + 2) := by exact_mod_cast root.ge.trans (pow_le_pow_left₀ nonneg (Nat.le_ceil x) _)
  have many : z₀ + 2 < ⌈x⌉₊ := lt_of_not_ge fun few => by have := Nat.pow_le_pow_left few (e + 2); omega
  obtain ⟨z, hz⟩ : ∃ z, ⌈x⌉₊ = z + 1 := ⟨⌈x⌉₊ - 1, by omega⟩
  have below : z ^ (e + 2) ≤ 2 * n := by
    exact_mod_cast (pow_le_pow_left₀ z.cast_nonneg (Nat.lt_ceil.1 (by omega)).le (e + 2)).trans root.le
  have twice := Nat.mul_le_mul (grows z (by omega)) (show 2 ≤ z by omega)
  rw [← pow_succ] at twice
  rw [hz, pow_mul] at hard
  have length : 2 * n ≤ (2 * n) ^ (a + 1) := Nat.le_self_pow a.succ_ne_zero _
  have le : n ^ a ≤ (2 * n) ^ (a + 1) := (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) a.le_succ)
  exact ⟨z + 1, by omega, by have := twice.trans below; omega,
    (decoding_for_programs (by omega) (by omega) le_rfl hard).mono (Nat.pow_pos (by omega)) le⟩

/-- The exponents κ and κ α can be rounded to fractions, the first up and the second down, with room to spare. -/
theorem polylog_exponents {α κ : ℝ} (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) (hκ : κ > 1 / (2 * α - 1)) :
    0 < κ ∧ ∃ k μ D : ℕ, 0 < D ∧ μ < k + 1 ∧ k + 1 + D < 2 * μ ∧ κ * D ≤ k ∧ (μ + 1 : ℕ) ≤ κ * α * D := by
  have slope : 0 < 2 * α - 1 := by linarith [hα.1]
  have κ0 : 0 < κ := (one_div_pos.2 slope).trans hκ
  have gap : 0 < κ * (2 * α - 1) - 1 := sub_pos.2 ((div_lt_iff₀ slope).1 hκ)
  obtain ⟨D, large⟩ := exists_nat_gt (6 / (κ * (2 * α - 1) - 1))
  have D0 : (0 : ℝ) < D := (div_pos (by norm_num) gap).trans large
  rw [div_lt_iff₀ gap] at large
  have pos := mul_pos κ0 D0
  have less := mul_lt_mul_of_pos_left hα.2 pos
  have k₁ := Nat.le_ceil (κ * D)
  have k₂ := Nat.ceil_lt_add_one pos.le
  have μ₁ := Nat.floor_le (show 0 ≤ κ * α * D - 1 by linarith)
  have μ₂ := Nat.lt_floor_add_one (κ * α * D - 1)
  refine ⟨κ0, ⌈κ * D⌉₊, ⌊κ * α * D - 1⌋₊, D, Nat.cast_pos.1 D0, ?_, ?_, k₁, by push_cast; linarith⟩ <;>
    exact (Nat.cast_lt (α := ℝ)).1 (by push_cast; linarith)

/-- Bounds on the number t = ⌈L ^ κ⌉ of errors and on t ^ α, in integer powers of `L`. -/
theorem polylog_bounds {L α κ : ℝ} {k μ D : ℕ} (one : 1 < L) (κ0 : 0 < κ) (α0 : 0 ≤ α) (hk : κ * D ≤ k) (hμ : μ ≤ κ * α * D) :
    1 < ⌈L ^ κ⌉₊ ∧ (⌈L ^ κ⌉₊ : ℝ) ^ D ≤ 2 ^ D * L ^ k ∧ L ^ μ ≤ ((⌈L ^ κ⌉₊ : ℝ) ^ α) ^ D := by
  have L0 : 0 ≤ L := by linarith
  have big := Real.one_lt_rpow one κ0
  refine ⟨Nat.lt_ceil.2 (by simpa using big), ?_, ?_⟩
  · calc (⌈L ^ κ⌉₊ : ℝ) ^ D ≤ (2 * L ^ κ) ^ D := by gcongr; exact Nat.ceil_le_two_mul (by linarith)
      _ = 2 ^ D * L ^ (κ * D) := by rw [mul_pow, Real.rpow_mul_natCast L0]
      _ ≤ 2 ^ D * L ^ k := by rw [← Real.rpow_natCast L]; gcongr; exact one.le
  · calc L ^ μ ≤ L ^ (κ * α * D) := by rw [← Real.rpow_natCast]; gcongr; exact one.le
      _ = ((L ^ κ) ^ α) ^ D := by rw [Real.rpow_mul_natCast L0, Real.rpow_mul L0]
      _ ≤ _ := by gcongr; exact Nat.le_ceil _

/-- Polylog-Decoding gives its working form, with fractions that still satisfy the paper's inequality. -/
theorem polylogDecoding_for_programs (h : PolylogDecoding 𝒜) :
    ∃ κ μ D : ℕ, 0 < D ∧ μ < κ ∧ κ + D < 2 * μ ∧ @PolylogDecodingForPrograms 𝒜.subroutines κ μ D := by
  let _ := 𝒜.subroutines
  obtain ⟨α, hα, κ, hκ, hard⟩ := h
  obtain ⟨κ0, k, μ, D, D0, lt, gap, hk, hμ⟩ := polylog_exponents hα hκ
  obtain ⟨N₀, hard⟩ := eventually_atTop.1 hard
  refine ⟨k + 1, μ, D, D0, lt, gap, ?_⟩
  unfold PolylogDecodingForPrograms
  filter_upwards [eventually_ge_atTop (N₀ + 1), Large.lg (eventually_ge_atTop 2), Large.lg (eventually_ge_atTop (2 ^ D * 2 ^ k)),
    Large.lg (eventually_ge_atTop (2000 ^ D))] with n large two absorbs₁ absorbs₂
  replace hard := hard (2 * n) (by omega)
  beta_reduce at hard
  -- The real logarithm `L` of the length lies between ℓ = ⌊log n⌋ and 2 ℓ.
  have double : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by rw [mul_comm, Nat.log_mul_base one_lt_two (by omega)]
  have lo := Real.natLog_two_le_logb (2 * n)
  have hi := Real.logb_lt_natLog_two_add_one (2 * n)
  have top := Nat.lt_pow_succ_log_self one_lt_two n
  rw [double, Nat.cast_succ] at lo hi
  generalize Real.logb 2 ((2 * n : ℕ) : ℝ) = L at *
  generalize Nat.log 2 n = ℓ at *
  have two' : (2 : ℝ) ≤ ℓ := by exact_mod_cast two
  obtain ⟨many, few, strong⟩ := polylog_bounds (L := L) (by linarith) κ0 (by linarith [hα.1]) hk hμ
  generalize ⌈L ^ κ⌉₊ = t at *
  refine ⟨t, many, ?_, fun l hl => ?_⟩
  · calc t ^ D ≤ 2 ^ D * (2 * ℓ) ^ k := by rify; exact few.trans (by gcongr <;> linarith)
      _ ≤ ℓ ^ (k + 1) := by rw [mul_pow, ← mul_assoc, Nat.pow_succ']; exact Nat.mul_le_mul_right _ absorbs₁
  -- The translation needs a size of at least `n`, so raise `l` to an `m` that is at least ℓ.
  obtain ⟨m, lm, ℓm, hm⟩ : ∃ m, l ≤ m ∧ ℓ ≤ m ∧ m ^ D ≤ ℓ ^ μ := by
    rcases le_total l ℓ with le | le
    exacts [⟨ℓ, le, le_rfl, Nat.pow_le_pow_right (by omega) (by omega)⟩, ⟨l, le_rfl, le, hl⟩]
  have room : ((2000 * m : ℕ) : ℝ) ≤ (t : ℝ) ^ α := by
    refine le_of_pow_le_pow_left₀ D0.ne' (Real.rpow_nonneg t.cast_nonneg α)
      (le_trans ?_ ((pow_le_pow_left₀ ℓ.cast_nonneg (by linarith) _).trans strong))
    have : (2000 * m) ^ D ≤ ℓ ^ (μ + 1) := by rw [mul_pow, Nat.pow_succ']; exact Nat.mul_le_mul absorbs₂ hm
    exact_mod_cast this
  have size : (2 ^ (2 * m)) ^ 1000 ≤ ⌊(2 : ℝ) ^ (t : ℝ) ^ α⌋₊ := by
    rw [← pow_mul, show 2 * m * 1000 = 2000 * m by ring]
    refine Nat.le_floor ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two room
  have length : n ≤ 2 ^ (2 * m) := top.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  exact (decoding_for_programs (K := 2 ^ (2 * m)) (Nat.le_self_pow (by omega) 2) length size hard).mono (Nat.two_pow_pos l)
    (Nat.pow_le_pow_right two_pos (by omega))

end DecodingToLWE
