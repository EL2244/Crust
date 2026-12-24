import AESIndependence.Theorems.Inversion

/-!
# Inversion and few inputs: Theorem 7.6(b)

If `t ≤ τ⁴ q`, then `θ`, `μ₂`, `Λ` and `ν` are all of the order of `τ`, and so is the factor by which three rounds
shrink the bias.
-/

namespace AESIndependence
open Equiv Real Setting InversionColumn

variable {σ : Setting} {τ δ : ℝ}

private theorem mixes_of_one_le {V : Type} [AddCommGroup V] [Fintype V] {gs : List (Perm V)} {t : ℕ}
    {U : Subgroup (Perm V)} {α : ℝ} (h : 1 ≤ α) : Mixes gs t U α :=
  Mixes.mono (α := 1) (fun f => by simpa using pow_le_pow_left₀ (norm_nonneg _) ((tuples V t).norm_keyed_le gs f) 2)
    zero_le_one h

namespace Setting.InversionBased

/-- The two numbers of Definition 9.2. -/
theorem few_inputs (h : σ.InversionBased) (ha : 3 ≤ σ.a) (pos : 0 < τ) (small : τ ≤ 1 / 4)
    (few : σ.t ≤ τ ^ 4 * Fintype.card σ.F) : TwoDivisions σ.cipher.round σ.t σ.columnGroup (2.3 * τ) τ := by
  have hq : (0 : ℝ) < Fintype.card σ.F := Nat.cast_pos.2 Fintype.card_pos
  have ht : (2 : ℝ) ≤ σ.t := mod_cast σ.two_le_t
  have square : τ ^ 2 ≤ τ / 4 := by nlinarith
  have fourth : τ ^ 4 ≤ τ / 64 := by linarith [pow_le_pow_left₀ (sq_nonneg τ) square 2]
  have inputs : (σ.t / Fintype.card σ.F : ℝ) ≤ τ ^ 4 := (div_le_iff₀ hq).2 few
  have one : (Fintype.card σ.F : ℝ)⁻¹ ≤ τ ^ 4 := by rw [← one_div, div_le_iff₀ hq]; linarith
  have root : (√(Fintype.card σ.F : ℝ))⁻¹ ≤ τ ^ 2 := by
    rw [← sqrt_inv, ← sqrt_sq (sq_nonneg τ)]; exact sqrt_le_sqrt (by linarith)
  have word : Mixes [inversion σ.F] σ.t (scalings σ.F) (0.3 * τ) :=
    (mixes_inversion_few σ.t).mono (by positivity) (by linarith)
  have columns : σ.ColumnsCosLE τ := by
    let _ := ZMod.algebra σ.F 2
    refine (cosLE_columns σ.card_word σ.four_le_b σ.one_le_m σ.two_le_a h.connected).mono ?_
    have : 0 ≤ (√(Fintype.card σ.F : ℝ))⁻¹ * (Fintype.card σ.F : ℝ)⁻¹ := by positivity
    simp only [div_eq_mul_inv, mul_inv]
    obtain parity | parity := Nat.mod_two_eq_zero_or_one σ.a <;> rw [parity] <;> push_cast <;> linarith
  exact twoDivisions (h.superBoxesMix word (torusBound_few_inputs ha σ.two_le_t pos small few) (2.3 * τ)
    ⟨by linarith, by positivity, by positivity, by linarith [pow_pos pos 2, pow_pos pos 4]⟩) columns (by linarith)

/-- The bounds on the norms. They say something only if `τ < 1 / 4`. -/
theorem shrinksBias (h : σ.InversionBased) (ha : 3 ≤ σ.a) (pos : 0 < τ) (few : σ.t ≤ τ ^ 4 * Fintype.card σ.F) :
    ShrinksBias (σ.cipher.rounds 3) σ.t (4 * τ) ∧ (σ.m = 1 → ShrinksBias (σ.cipher.rounds 2) σ.t (4 * τ)) := by
  have range := σ.t_add_two_le.trans σ.card_state.ge
  obtain small | large := le_total τ (1 / 4)
  · have divisions := h.few_inputs ha pos small few
    refine ⟨Mixes.shrinksBias (divisions.three_rounds (by linarith [sq_nonneg τ])) (by positivity) range, fun hm => ?_⟩
    have two := divisions.three_keys.mono (β := 4 * τ) (by positivity) (by linarith)
    have single : ∀ m, m = 1 → alternatingGroup _ ≤ each (Fin m) (alternatingGroup (Fin σ.a → σ.F)) := by
      rintro _ rfl; exact Columns.alternatingGroup_le_each
    rw [le_antisymm divisions.angle.left_le (single _ hm)] at two
    exact Mixes.shrinksBias two (by positivity) range
  · have any (r) : ShrinksBias (σ.cipher.rounds r) σ.t (4 * τ) :=
      Mixes.shrinksBias (mixes_of_one_le (by linarith)) (by positivity) range
    exact ⟨any 3, fun _ => any 2⟩

/-- With `τ = 2 ^ (-δ b / 4)`, three rounds multiply the squared length by `τ`. That is `δ b / 24` halvings a round. -/
theorem halvesEvery_few (h : σ.InversionBased) (ha : 3 ≤ σ.a) (few : σ.t ≤ (2 ^ σ.b : ℝ) ^ (1 - δ))
    (large : 16 ≤ δ * σ.b) : HalvesEvery σ.cipher.round σ.t (24 / (δ * σ.b)) := by
  have nonzero : δ * σ.b ≠ 0 := by linarith
  obtain ⟨z, pos, power⟩ : ∃ z : ℝ, 0 < z ∧ ∀ y : ℝ, z ^ y = 2 ^ (-(δ * σ.b * y / 12)) :=
    ⟨2 ^ (-(δ * σ.b / 12)), by positivity, fun y => by rw [← rpow_mul zero_le_two]; congr 1; ring⟩
  have below (y : ℝ) (j : ℕ) (hj : j ≤ δ * σ.b * y / 12) : z ^ y ≤ (2 ^ j)⁻¹ := by
    rw [power, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hj)
  have small : z ^ 3 ≤ (2 ^ 4)⁻¹ := rpow_natCast z 3 ▸ below _ 4 (by push_cast; linarith)
  have divisions := h.few_inputs ha (pow_pos pos 3) (by linarith) (few.trans_eq (by
    rw [σ.card_word, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← rpow_natCast z, power, ← rpow_natCast,
      ← rpow_mul zero_le_two, ← rpow_add two_pos]
    congr 1; push_cast; ring))
  have le_one : z ≤ 1 := le_of_pow_le_pow_left₀ three_ne_zero zero_le_one (by linarith)
  refine divisions.halvesEvery_of_root pos le_one ?_ ((below _ 2 ?_).trans (by norm_num))
  · linarith [mul_le_mul_of_nonneg_right small (pow_pos pos 3).le, mul_le_mul_of_nonneg_right le_one (pow_pos pos 6).le,
      pow_pos pos 3]
  · rw [mul_div_cancel₀ _ nonzero]; norm_num

/-- If `δ b < 16`, then part (a) gives the same bound, with sixteen times its constant for three or more words. -/
theorem closeAfter_few (h : σ.InversionBased) (ha : 3 ≤ σ.a) (pos : 0 < δ) (few : σ.t ≤ (2 ^ σ.b : ℝ) ^ (1 - δ)) :
    σ.CloseAfter (2 ^ 21 * (σ.k * σ.t + σ.s / σ.b) / δ) := by
  have ht : (2 : ℝ) ≤ σ.t := mod_cast σ.two_le_t
  have hb : (0 : ℝ) < σ.b := Nat.cast_pos.2 (by linarith [σ.four_le_b])
  have hk : (1 : ℝ) ≤ σ.k := Nat.one_le_cast.2 (Nat.mul_pos σ.one_le_m (two_pos.trans_le σ.two_le_a))
  have hδ : δ ≤ 1 := not_lt.1 fun big => by
    linarith [rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (n := σ.b) one_le_two) (show 1 - δ ≤ 0 by linarith)]
  have one_le : 1 ≤ (σ.k * σ.t + σ.s / σ.b) / δ := (one_le_div pos).2 (by nlinarith [div_pos σ.s_pos hb])
  have total : σ.n * σ.t + σ.s = δ * σ.b * ((σ.k * σ.t + σ.s / σ.b) / δ) := by rw [n]; push_cast; field_simp
  rw [mul_div_assoc]
  generalize (σ.k * σ.t + σ.s / σ.b) / δ = x at one_le total
  obtain large | small := le_total 16 (δ * σ.b)
  · refine (closeAfter (h.halvesEvery_few ha few large)).mono ?_
    have : 24 / (δ * σ.b) * σ.halvings ≤ 24 * x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), halvings]; linarith [σ.n.cast_nonneg (α := ℝ)]
    linarith
  · exact (closeAfter_linear (h.three_words ha) (by norm_num)).mono
      (by linarith [mul_le_mul_of_nonneg_right small (zero_le_one.trans one_le)])

end Setting.InversionBased

theorem inversion_few_inputs : InversionFewInputs := by
  refine ⟨fun σ h ha => ?_, fun σ h ha δ pos few => ⟨h.closeAfter_few ha pos few, fun large =>
    (closeAfter (h.halvesEvery_few ha few large)).mono (by rw [mul_div_right_comm]; linarith)⟩⟩
  have ht : (0 : ℝ) < σ.t := Nat.cast_pos.2 (two_pos.trans_le σ.two_le_t)
  refine h.shrinksBias ha (by positivity) ?_
  rw [← rpow_natCast _ 4, ← rpow_mul (by positivity), σ.card_word]
  norm_num

end AESIndependence
