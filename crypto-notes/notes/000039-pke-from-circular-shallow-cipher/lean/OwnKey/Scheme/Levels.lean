import BlockCiphers.Standard.Translation.Encryption
import OwnKey.Background.Lengths
import Shared.Cryptography.Monotonic

/-! # Levels of security

The formalization of the companion paper (note 000023) has fractions for exponents. By "size 2^((log t)^(a/b))" it means every size
2^k with k^b ≤ (log t)^a. This file passes between its levels and ours. -/

namespace OwnKey
open Cryptography Filter

variable {a b : ℕ} {β γ : ℝ}

theorem le_floor_rpow_fraction_iff {k u : ℕ} (pos : 0 < b) : k ≤ ⌊(u : ℝ) ^ (a / b : ℝ)⌋₊ ↔ k ^ b ≤ u ^ a := by
  rw [Nat.le_floor_iff (by positivity), div_eq_mul_inv, Real.rpow_natCast_mul u.cast_nonneg,
    Real.le_rpow_inv_iff_of_pos k.cast_nonneg (by positivity) (Nat.cast_pos.2 pos), Real.rpow_natCast]
  norm_cast

open BlockCiphers in
/-- The conclusion of the companion paper at the exponent a/b gives PKE(β) up to it. Its `Standard.PKE` rounds the size
up, where ours rounds down. -/
theorem pke_of_encryption (h : ThreeXors.Encryption a b) (a_pos : 0 < a) (b_pos : 0 < b) (le : β ≤ a / b) : PKE β :=
  Standard.ccaEncryptionExists_of_le ((Standard.pke_of_encryption h a_pos b_pos).mono le) <| .of_forall fun t =>
    ⟨Nat.floor_pos.2 (Real.one_le_rpow one_le_two (Real.rpow_nonneg (Real.logb_two_natCast_nonneg t) β)),
      Nat.floor_le_ceil _⟩

private theorem exists_fraction_between (nonneg : 0 ≤ β) (lt : β < γ) :
    ∃ a b : ℕ, 0 < b ∧ β < a / b ∧ (a / b : ℝ) < γ := by
  obtain ⟨q, between⟩ := exists_rat_btwn lt
  lift q to ℚ≥0 using Rat.cast_nonneg.1 (nonneg.trans between.1.le)
  rw [Rat.cast_nnratCast, NNRat.cast_def] at between
  exact ⟨q.num, q.den, q.den_pos, between⟩

/-- The theorems that we import turn a hypothesis at an exponent g/h > 1 into encryption at every smaller fraction. If
the hypothesis holds at all fractions between 1 and γ, we get PKE(β) for all β < γ. -/
theorem pke_of_fractions {Hypothesis : ℕ → ℕ → Prop} (one_lt : 1 < γ) (lt : β < γ)
    (scheme : ∀ g h a b, 0 < h → 0 < b → h < g → a * h < g * b → Hypothesis g h → ThreeXors.Encryption a b)
    (holds : ∀ g h : ℕ, 0 < h → h < g → (g / h : ℝ) < γ → Hypothesis g h) : PKE β := by
  -- Choose fractions with max(β, 1) < a/b < g/h < γ.
  obtain ⟨a, b, b_pos, above, below⟩ := exists_fraction_between (by positivity) (max_lt lt one_lt)
  obtain ⟨g, h, h_pos, between, below⟩ := exists_fraction_between (by positivity) below
  obtain ⟨β_lt, one_lt⟩ := max_lt_iff.1 above
  have b_lt : b < a := Nat.cast_lt.1 ((one_lt_div (Nat.cast_pos.2 b_pos)).1 one_lt)
  have h_lt : h < g := Nat.cast_lt.1 ((one_lt_div (Nat.cast_pos.2 h_pos)).1 (one_lt.trans between))
  rw [div_lt_div_iff₀ (Nat.cast_pos.2 b_pos) (Nat.cast_pos.2 h_pos)] at between
  exact pke_of_encryption (scheme g h a b h_pos b_pos h_lt (mod_cast between) (holds g h h_pos h_lt below))
    (b_pos.trans b_lt) b_pos β_lt.le

/-- For β > 1, the size 2^((log t)^β) is above every polynomial. -/
theorem PKE.polynomially (h : PKE β) (one_lt : 1 < β) : CCAEncryptionExists Polynomially := by
  obtain ⟨_, _, _, E, efficient, secure⟩ := h
  refine ⟨_, _, _, E, efficient, fun c => secure.of_le (by monotonic) ?_⟩
  have above := superpolynomial_quasiPolynomial one_lt c
  filter_upwards [above, eventually_gt_atTop 0] with t above pos using ⟨Nat.pow_pos pos, above⟩

end OwnKey
