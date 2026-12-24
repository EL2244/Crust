import AESIndependence.AES.Relabelling
import AESIndependence.Theorems.FewInputs
import AESIndependence.Theorems.Limits

/-!
# AES with independent round keys is almost t-wise independent

AES meets the hypotheses of Theorem 7.6. For every `t`, the climb then goes as follows.

* One inversion between two keys does the work of the scalings of its byte, up to 0.511 (`mixes_inversion_byte`).
* What it leaves has cosine at most 0.874 with what the scalings behind the matrix fix (`torusBound_bytes`).
* So three keys do the work of the even permutations of each column, up to 0.9274 (`TorusBound.mixes`).
* The columns and the rows have cosine at most 0.1302 (`columnsCosLE_bytes`).
* So no bias survives four keys, and it is halved at a fixed rate (`TwoDivisions.halvesEvery`).

`InversionBased.bytes` puts these steps together. After `128 (t - 1) + s` halvings the relative error is `2 ^ (-s)`. The
statements about other ciphers are proved in `Theorems`.
-/

noncomputable section
namespace AESIndependence

namespace AES

variable {t r : ℕ} {s c : ℝ}

/-- AES within the conventions of Section 7. -/
def setting (two_le : 2 ≤ t) (ht : t ≤ 2 ^ 128 - 2) : Setting where
  F := GF256; m := 4; a := 4; b := 8; t := t; s := 128
  cipher := design
  card_word := card_GF256
  four_le_b := by decide
  two_le_a := by decide
  two_le_t := two_le
  t_le := ht
  s_pos := by norm_num

theorem inversionBased (two_le : 2 ≤ t) (ht : t ≤ 2 ^ 128 - 2) : (setting two_le ht).InversionBased :=
  ⟨fun _ _ => sbox_isInversionThenAffine, fun _ => mixColumn_isFieldLinear, fun _ => mixColumn_isMDS, shift_connected⟩

theorem card_state : Fintype.card FieldState = 2 ^ 128 := by
  simp only [Fintype.card_fun, Fintype.card_fin, card_GF256, ← pow_mul]

/-! ## The cost of a halving -/

theorem shrinksBias (h : HalvesEvery design.round t c) (hc : 0 < c) (ht : t ≤ 2 ^ 128 - 2) (hr : 2 ≤ r) :
    ShrinksBias (rounds r) t (2 ^ (-((r - 2) / c))) := by
  have mixes := h r ((r - 2) / c) (div_nonneg (sub_nonneg.2 (mod_cast hr)) hc.le)
    (by rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel])
  rw [rounds_eq]
  exact (mixes_of_design mixes).shrinksBias (by positivity) (by rw [card_state]; omega)

/-- For every `t`, AES halves the bias once in 47 rounds. -/
theorem halves_bias (two_le : 2 ≤ t) (ht : t ≤ 2 ^ 128 - 2) :
    2 ≤ r → ShrinksBias (rounds r) t (2 ^ (-((r - 2) / 47 : ℝ))) :=
  shrinksBias ((inversionBased two_le ht).bytes rfl rfl) (by norm_num) ht

theorem halves_bias_sixteen : 2 ≤ r → ShrinksBias (rounds r) 16 (2 ^ (-((r - 2) / 13 : ℝ))) :=
  shrinksBias (t := 16) ((inversionBased (t := 16) (by norm_num) (by norm_num)).bytes_sixteen rfl rfl le_rfl)
    (by norm_num) (by norm_num)

theorem halves_bias_four : 2 ≤ r → ShrinksBias (rounds r) 4 (2 ^ (-((r - 2) / 7 : ℝ))) :=
  shrinksBias (t := 4) ((inversionBased (t := 4) (by norm_num) (by norm_num)).bytes_four rfl rfl le_rfl)
    (by norm_num) (by norm_num)

theorem halves_bias_three : 2 ≤ r → ShrinksBias (rounds r) 3 (2 ^ (-((r - 2) / 3.5 : ℝ))) :=
  shrinksBias (t := 3) (halvesEvery_three (σ := setting (t := 3) (by norm_num) (by norm_num)) rfl rfl rfl
    (fun _ _ => sbox_isInversionThenAffine.isEquivalent)
    (fun _ => ⟨mixColumn_isFieldLinear, mixColumn_isMDS.invertibleBlocks (by decide)⟩) shift_connected)
    (by norm_num) (by norm_num)

/-! ## The number of halvings -/

theorem pointwiseClose (h : 2 ≤ r → ShrinksBias (rounds r) t (2 ^ (-((r - 2) / c)))) (hc : 0 < c) (two_le : 2 ≤ t)
    (hs : 0 < s) (hr : 2 + c * (128 * (t - 1) + s) ≤ r) : PointwiseClose (rounds r) t (2 ^ (-s)) := by
  have pos : 0 < c * (128 * (t - 1) + s) := mul_pos hc (by linarith [show (2 : ℝ) ≤ t from mod_cast two_le])
  have halved := h (by exact_mod_cast (show (2 : ℝ) ≤ r by linarith))
  rw [rounds_eq] at halved ⊢
  exact ShrinksBias.pointwiseClose_of_halvings (V := FieldState) halved card_state (by omega)
    ((le_div_iff₀' hc).2 (by push_cast; linarith))

/-- Theorem 1.1, with one round to spare. -/
theorem almost_independent (two_le : 2 ≤ t) (ht : t ≤ 2 ^ 128 - 2) (hs : 0 < s)
    (hr : 2 + 47 * (128 * (t - 1) + s) ≤ r) : PointwiseClose (rounds r) t (2 ^ (-s)) :=
  pointwiseClose (halves_bias two_le ht) (by norm_num) two_le hs hr

end AES

theorem aes_is_almost_independent : AESIsAlmostIndependent := fun t _ _ two_le ht hs hr =>
  AES.almost_independent two_le ht hs (by linarith [show (2 : ℝ) ≤ t from mod_cast two_le])

theorem aes_round_counts : AESRoundCounts := by
  have suffice {t rounds : ℕ} {c : ℝ} (h : ∀ {r : ℕ}, 2 ≤ r → ShrinksBias (AES.rounds r) t (2 ^ (-((r - 2) / c))))
      (numbers : 0 < c ∧ 2 ≤ t ∧ 2 + c * (128 * t) ≤ rounds) (r : ℕ) (hr : r ≥ rounds) :
      PointwiseClose (AES.rounds r) t (2 ^ (-128 : ℝ)) :=
    AES.pointwiseClose h numbers.1 numbers.2.1 (by norm_num) (by linarith [numbers.2.2, (Nat.cast_le (α := ℝ)).2 hr])
  exact ⟨suffice AES.halves_bias_three (by norm_num), suffice AES.halves_bias_four (by norm_num),
    suffice AES.halves_bias_sixteen (by norm_num), fun t two_le ht =>
      suffice (AES.halves_bias two_le ht) ⟨by norm_num, two_le, by push_cast; linarith [t.cast_nonneg (α := ℝ)]⟩⟩

theorem aes_halves_bias : AESHalvesBias := fun _ _ => AES.halves_bias

theorem aes_resists_adaptive_queries : AESResistsAdaptiveQueries := fun r =>
  ⟨keyAlternating (AES.unkeyedRound r) r, AES.encrypt_eq r, fun t ε ht close => by
    rw [AES.rounds_eq] at close
    exact OptimalRounds.queryIndist_of_pointwise (V := AES.FieldState) (e := keyAlternating (AES.unkeyedRound r) r)
      close (ht.trans AES.card_state.ge)⟩

theorem aes_range_is_largest : AESRangeIsLargest := fun r s hs => by
  have := charP_of_card_eq_prime_pow AES.card_GF256
  let _ := ZMod.algebra AES.GF256 2
  have even := translations_le_alternatingGroup (V := AES.FieldState) (by rw [AES.card_state]; norm_num)
  rw [AES.rounds_eq]
  exact not_close_on_all_but_one even (AES.card_state.trans (by norm_num)) _ r (two_rpow_neg_lt_one hs)

theorem aes_needs_linearly_many_rounds : AESNeedsLinearlyManyRounds := fun t r s two_le ht hs close => by
  rw [AES.rounds_eq] at close
  simpa only [Nat.cast_ofNat] using
    (lower_bounds AES.FieldState 128 t r s (AES.unkeyedRound r) AES.card_state two_le ht hs close).2.1

theorem aes_limits_in_statistical_distance : AESLimitsInStatisticalDistance := by
  have := charP_of_card_eq_prime_pow AES.card_GF256
  let _ := ZMod.algebra AES.GF256 2
  have even := translations_le_alternatingGroup (V := AES.FieldState) (by rw [AES.card_state]; norm_num)
  refine ⟨fun r ε near => ?_, fun t r two_le ht near => ?_⟩ <;> simp only [AES.rounds_eq] at near
  · exact half_le_of_statisticallyClose even (AES.card_state.trans (by norm_num)) _ near
  · simpa only [Nat.cast_ofNat] using
      OptimalRounds.rounds_ge_inputs_of_statistical (V := AES.FieldState) (n := 128) AES.card_state two_le ht near

end AESIndependence
