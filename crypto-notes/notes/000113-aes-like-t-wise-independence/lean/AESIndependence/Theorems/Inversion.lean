import AESIndependence.Theorems.AnySBox
import AESIndependence.InversionColumn

/-!
# Inversion: Theorem 7.6(a) and (c)

These are the rows of the table in Section 12.5. Each takes the factor `θ` with which one inversion does the work of the
scalings, and the bound `μ₂` for the scalings behind the matrix. They give `Λ`, and with `ν` the cost of a halving.

The row for columns of two words starts at 28 bits, where the paper's starts at 24.
-/

namespace AESIndependence
open Equiv Real Setting InversionColumn

theorem IsInversionThenAffine.isEquivalent {F : Type} [Field F] {S : Perm F} (h : IsInversionThenAffine S) :
    IsEquivalentToInversion S :=
  have ⟨A, c, hS⟩ := h
  ⟨A, .refl F, c, 0, by simpa using hS⟩

namespace Setting.InversionBased

variable {σ : Setting}

theorem superBoxesMix (h : σ.InversionBased) {θ μ : ℝ} (word : Mixes [inversion σ.F] σ.t (scalings σ.F) θ)
    (torus : TorusBound σ.F σ.a σ.t μ) (Λ : ℝ)
    (numbers : θ ^ 2 ≤ 1 ∧ 0 < μ ∧ 0 < Λ ∧ θ ^ 2 + (1 - θ ^ 2) * μ * Λ ≤ Λ ^ 2 := by norm_num) : σ.SuperBoxesMix Λ :=
  fun c => torus.mixes (two_pos.trans_le σ.two_le_a) (h.fieldLinear c) (h.mds c) (h.sbox c) (fun _ => h.sbox _ _) word
    numbers.1 numbers.2.1 numbers.2.2.1 numbers.2.2.2

/-! ## Columns of four bytes -/

private theorem card_byte (hb : σ.b = 8) : Fintype.card σ.F = 256 := by rw [σ.card_word, hb]; rfl

private theorem few_bytes (hb : σ.b = 8) {t : ℕ} (ht : σ.t ≤ t) :
    Mixes [inversion σ.F] σ.t (scalings σ.F) ((16 + t) / 256) := by
  refine (mixes_inversion_few σ.t).mono (by positivity) ?_
  rw [card_byte hb, show ((256 : ℕ) : ℝ) = 16 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  linarith [show (σ.t : ℝ) ≤ t from mod_cast ht]

theorem bytes (h : σ.InversionBased) (ha : σ.a = 4) (hb : σ.b = 8) : HalvesEvery σ.cipher.round σ.t 47 :=
  have boxes := h.superBoxesMix (μ := 0.874) (mixes_inversion_byte (card_byte hb).ge σ.t)
    (ha ▸ torusBound_bytes (card_byte hb) σ.t) 0.9274
  (twoDivisions boxes (columnsCosLE_bytes h.connected ha hb) (by norm_num)).halvesEvery (κ := 0.1217)
    (by norm_num) (by norm_num) (by norm_num)

theorem bytes_sixteen (h : σ.InversionBased) (ha : σ.a = 4) (hb : σ.b = 8) (ht : σ.t ≤ 16) :
    HalvesEvery σ.cipher.round σ.t 13 :=
  have boxes := h.superBoxesMix (μ := 0.644) (few_bytes hb ht) (ha ▸ torusBound_bytes_sixteen (card_byte hb) ht) 0.658
  (twoDivisions boxes (columnsCosLE_bytes h.connected ha hb) (by norm_num)).halvesEvery (κ := 0.49)
    (by norm_num) (by norm_num) (by norm_num)

theorem bytes_four (h : σ.InversionBased) (ha : σ.a = 4) (hb : σ.b = 8) (ht : σ.t ≤ 4) :
    HalvesEvery σ.cipher.round σ.t 7 :=
  have boxes := h.superBoxesMix (μ := 0.506) (few_bytes hb ht) (ha ▸ torusBound_bytes_four (card_byte hb) ht) 0.515
  (twoDivisions boxes (columnsCosLE_bytes h.connected ha hb) (by norm_num)).halvesEvery_of_root (z := 0.81)
    (by norm_num) (by norm_num) (by norm_num) (by rw [← Nat.cast_ofNat (n := 7), rpow_natCast]; norm_num)

/-! ## Words of any size -/

theorem large_words (h : σ.InversionBased) (ha : 3 ≤ σ.a) (hb : 10 ≤ σ.b) : HalvesEvery σ.cipher.round σ.t 39 :=
  have boxes := h.superBoxesMix (mixes_inversion_ten_bits (σ.le_card hb) σ.t)
    (torusBound_large_words ha (σ.le_card hb) σ.t) 0.9149
  (twoDivisions boxes (columnsCosLE h.connected 32 (σ.le_card hb) 3 (.inl rfl) 0.0951) (by norm_num)).halvesEvery
    (κ := 0.14745) (by norm_num) (by norm_num) (by norm_num)

theorem two_words (h : σ.InversionBased) (ha : σ.a = 2) (hb : 28 ≤ σ.b) : HalvesEvery σ.cipher.round σ.t 86 :=
  have boxes := h.superBoxesMix (μ := 0.9575) (mixes_inversion_large (σ.le_card hb) σ.t)
    (ha ▸ torusBound_two_words (σ.le_card hb) σ.t) 0.96
  (twoDivisions boxes (columnsCosLE h.connected 32 (σ.le_card (b := 10) (by omega)) 3 (.inl rfl) 0.0951)
    (by norm_num)).halvesEvery (κ := 0.07) (by norm_num) (by norm_num) (by norm_num)

/-- For small words one may wait for each word to mix, as in Theorem 7.5. With at most `b` bits, the gap is at least
`4 / 2 ^ b`. -/
theorem hasWordGap (h : σ.InversionBased) {b : ℕ} (five : 5 ≤ b) (hb : σ.b ≤ b) : σ.HasWordGap (4 / 2 ^ b) := by
  have small : (4 / 2 ^ b : ℝ) ≤ 4 / 2 ^ 5 := by gcongr; exact one_le_two
  refine ⟨by positivity, by linarith, fun c i => ?_,
    fun c => (h.mds c).invertibleBlocks (two_pos.trans_le σ.two_le_a), h.connected⟩
  have gap := gap_of_inversion σ.F σ.b σ.card_word _ (h.sbox c i).isEquivalent
  obtain four | large := σ.four_le_b.eq_or_lt
  · linarith [gap.2 four.symm]
  · have : (4 / 2 ^ b : ℝ) ≤ 4 / 2 ^ σ.b := by gcongr; exact one_le_two
    have : (4 / 2 ^ σ.b : ℝ) ≤ 4 / 2 ^ 5 := by gcongr; exacts [one_le_two, large]
    have : (0 : ℝ) < 4 / 2 ^ σ.b := by positivity
    rw [gap.1 large]
    nlinarith

theorem small_words (h : σ.InversionBased) (hb : σ.b ≤ 9) : HalvesEvery σ.cipher.round σ.t (2 ^ 17) :=
  (h.hasWordGap (by norm_num) hb).four_bits.mono (by norm_num)

theorem three_words (h : σ.InversionBased) (ha : 3 ≤ σ.a) : HalvesEvery σ.cipher.round σ.t (2 ^ 17) :=
  (le_or_gt σ.b 9).elim h.small_words fun large => (h.large_words ha large).mono (by norm_num)

/-- The cost of a halving is bounded by an absolute constant. -/
theorem halvesEvery (h : σ.InversionBased) : HalvesEvery σ.cipher.round σ.t (2 ^ 30) := by
  obtain two | three := σ.two_le_a.eq_or_lt
  · obtain small | ten := le_or_gt σ.b 9
    · exact (h.small_words small).mono (by norm_num)
    obtain middle | large := le_or_gt σ.b 27
    · exact ((h.hasWordGap (by norm_num) middle).ten_bits ten).mono (by norm_num)
    · exact (h.two_words two.symm large).mono (by norm_num)
  · exact (h.three_words three).mono (by norm_num)

end Setting.InversionBased

theorem inversion_all_inputs : InversionAllInputs :=
  fun _ h => ⟨closeAfter_linear h.halvesEvery (by norm_num), fun ha hb => closeAfter (h.large_words ha hb),
    fun ha hb => closeAfter (h.two_words ha hb)⟩

theorem inversion_four_bytes : InversionFourBytes := fun σ h ha hb =>
  ⟨fun ht => (closeAfter (h.bytes_four ha hb ht)).mono (by linarith),
    fun ht => (closeAfter (h.bytes_sixteen ha hb ht)).mono (by linarith),
    (closeAfter (h.bytes ha hb)).mono (by linarith)⟩

end AESIndependence
