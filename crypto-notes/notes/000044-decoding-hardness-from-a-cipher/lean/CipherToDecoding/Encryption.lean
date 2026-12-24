import CipherToDecoding.Encryption.Decryption
import CipherToDecoding.Encryption.Hiding
import Shared.Cryptography.Noise.Encryption
import Shared.LinearAlgebra.GrowthTactic

/-!
# From decoding to public-key encryption

Noisy codewords are hard to decode because LPN is hard. This supplies the two decoding problems that Alekhnovich's
scheme needs, and `Encryption/` analyses the scheme at one length.

The scheme with negligible error, which runs in polynomial time on fair coins, is the shared library's variant for LPN.
-/

namespace CipherToDecoding
open Cryptography Filter Shared

variable {m k w : ℕ → ℕ} {c θ : ℝ}

/-- Random codes of length `m` and dimension `k`, both linear in `n`, are hard to decode from `w ≥ n ^ θ` errors. The
problem is LPN at the noise rate `w / m`, conditioned on the most likely number of errors. -/
theorem LowNoiseDecodingHard.search_codewords (h : LowNoiseDecodingHard) (c_pos : 0 < c) (θ_pos : 0 < θ)
    (length : ∀ n, m n ≤ 2 * n) (dimension : ∀ n, k n ≤ n) (rate : ∀ᶠ n : ℕ in atTop, c * n ≤ k n)
    (errors : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ θ ≤ w n ∧ 2 * w n ≤ m n) :
    Polynomially fun n => (decoding (m n) (k n) (w n)).SearchHard := by
  -- the noise rate is at least `k ^ (δ - 1)`, for a small `δ`
  obtain ⟨δ, δ_pos, δ_lt⟩ := exists_between (lt_min θ_pos one_pos)
  obtain ⟨δ_θ, δ_one⟩ := lt_min_iff.1 δ_lt
  have noise : ∀ᶠ n in atTop, (k n : ℝ) ^ (-(1 - δ)) ≤ w n / m n ∧ (w n / m n : ℝ) ≤ 1 / 2 := by
    have large : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ δ / (c * n) ≤ (n : ℝ) ^ θ / (2 * n) := by growth
    filter_upwards [rate, errors, large, eventually_gt_atTop 0] with n rate ⟨many, few⟩ large pos
    have pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
    have few : (2 * w n : ℝ) ≤ m n := by exact_mod_cast few
    have m_pos : (0 : ℝ) < m n := by linarith [Real.rpow_pos_of_pos pos θ]
    refine ⟨?_, (div_le_iff₀ m_pos).2 (by linarith)⟩
    calc (k n : ℝ) ^ (-(1 - δ)) = (k n : ℝ) ^ δ / k n := by
          rw [neg_sub, Real.rpow_sub ((mul_pos c_pos pos).trans_le rate), Real.rpow_one]
      _ ≤ (n : ℝ) ^ δ / (c * n) := by gcongr; exact dimension n
      _ ≤ (n : ℝ) ^ θ / (2 * n) := large
      _ ≤ w n / m n := by gcongr; exact_mod_cast length n
  have root : ∀ᶠ n in atTop, n ≤ k n ^ 2 := by
    have large : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ (c * n) ^ 2 := by growth
    filter_upwards [rate, large] with n rate large
    exact_mod_cast large.trans (pow_le_pow_left₀ (by positivity) rate 2)
  have lpn := Level.IsStandard.comp (L := Polynomially) (h.searchLPN (1 - δ) ⟨by linarith, by linarith⟩)
    (by monotonic) root
  have m_poly : PolyBounded m := ((PolyBounded.const 2).mul .id).mono length
  have k_poly : PolyBounded k := PolyBounded.id.mono dimension
  refine lpn.of_reduces (.linear (t := fun n => 2 * m n * (k n + 1) + k n + m n) (by monotonic) (by monotonic)
    (.const 1) (by fun_prop) (m_poly.add (.const 1)) ?_)
  filter_upwards [noise, errors] with n noise errors S ε _ hard
  have noisier := lpn_search_mono (S := S) (hard (m n) (by omega)) le_rfl le_rfl noise.1 noise.2 (by omega)
  exact_mod_cast decoding_of_lpn_at_mean noisier (by omega)

theorem codewords_are_hard_to_decode : CodewordsAreHardToDecode := by
  rintro h c ⟨c_pos, c_lt⟩ θ ⟨θ_pos, θ_lt⟩
  exact h.search_codewords (m := fun N => N) (half_pos c_pos) (half_pos θ_pos) (by omega)
    (fun N => Nat.floor_le_of_le (mul_le_of_le_one_left N.cast_nonneg c_lt.le)) (by growth)
    (.and (by growth) (by growth))

section Scheme
variable (h : LowNoiseDecodingHard) (θ_pos : 0 < θ) (errors : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ θ ≤ w n ∧ w n ≤ n)
include h θ_pos errors

/-- Noisy codewords look uniform, by the reduction from search to decision. -/
theorem LowNoiseDecodingHard.decision_codewords (dimension : ∀ n, n / 2 ≤ k n ∧ k n ≤ n) :
    Polynomially fun n => (decoding (2 * n) (k n) (w n)).DecisionHard := by
  have rate : ∀ᶠ n : ℕ in atTop, (1 / 3 : ℝ) * n ≤ k n := (eventually_ge_atTop 2).mono fun n large => by
    have : (n : ℝ) ≤ 3 * k n := by exact_mod_cast (by have := dimension n; omega : n ≤ 3 * k n)
    linarith
  have search := h.search_codewords (m := (2 * ·)) (by norm_num) θ_pos (fun _ => le_rfl) (fun n => (dimension n).2) rate
    (errors.mono fun _ => .imp_right (Nat.mul_le_mul_left 2))
  exact search.of_reduces (reduces_search_decision _ _ (by simpa using (PolyBounded.const 2).mul .id)
    (by simpa using PolyBounded.id.mono fun n => (dimension n).2))

/-- So do syndromes of `n + 1` bits, because a code of dimension `n / 2` has many more parity checks than that. -/
theorem LowNoiseDecodingHard.decision_syndromes :
    Polynomially fun n S ε => (syndromeDecoding (n + 1) (fixedWeight (2 * n) (w n))).map Prod.fst ≈[S, ε] unif _ := by
  have negligible : Polynomially fun n _ ε => 1 / 2 ^ (n / 8) ≤ ε :=
    (Negligible.inv_two_pow.comp (k := (· / 8)) (c := 2) (by growth)).polynomially
  refine ((h.decision_codewords θ_pos errors (k := (· / 2)) (by omega)).and negligible).of_reduces
    (.linear (t := fun n => 4 * (2 * n) ^ 3 + 32 * (2 * n) ^ 5) (by monotonic) (by monotonic) (.const 1) (by fun_prop)
      (.const 4) ?_)
  filter_upwards [eventually_ge_atTop 4] with n large S ε _ ⟨codewords, negligible⟩
  refine Indist.mono (syndrome_pseudorandom (S := S) (g := n / 8) codewords (by omega) (by omega)) le_rfl ?_
  rw [div_eq_mul_one_div, Nat.cast_ofNat]
  linarith

end Scheme

theorem LowNoiseDecodingHard.alekhnovichIsSecure (h : LowNoiseDecodingHard) : AlekhnovichIsSecure := by
  intro w θ θ_pos errors
  have codewords := h.decision_codewords θ_pos errors (k := fun n => n) (by omega)
  have negligible : Polynomially fun n _ ε => 1 / 2 ^ n ≤ ε := Negligible.inv_two_pow.polynomially
  refine (codewords.and ((h.decision_syndromes θ_pos errors).and negligible)).of_reduces
    (.linear (t := fun n => 28 * (2 * n) ^ 5) (by monotonic) (by monotonic) (.const 1) (by fun_prop) (.const 8) ?_)
  filter_upwards [eventually_gt_atTop 0] with n pos S ε _ ⟨codewords, syndromes, negligible⟩
  exact (Alekhnovich.hides (S := S) codewords syndromes pos (by omega)).mono le_rfl (by push_cast; linarith)

theorem LowNoiseDecodingHard.encryptionExists (h : LowNoiseDecodingHard) : EncryptionExists Polynomially := by
  refine (h.decisionLPN (1 / 2) ⟨by norm_num, by norm_num⟩).encryptionExists (C := 1) ?_
  filter_upwards [eventually_gt_atTop 0] with N pos
  have pos : (0 : ℝ) < N := by exact_mod_cast pos
  rw [sq, ← Real.rpow_add pos, ← neg_add, add_halves, Real.rpow_neg_one, mul_inv_cancel₀ pos.ne']

theorem decoding_gives_encryption : DecodingGivesEncryption := fun h => ⟨h.alekhnovichIsSecure, h.encryptionExists⟩

end CipherToDecoding
