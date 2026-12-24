import AESIndependence.Theorems.Setting
import AESIndependence.AnySBox
import AESIndependence.Rounds.MDS
import AESIndependence.Word

/-!
# S-boxes that can mix a word: Theorem 7.5 and Proposition 7.7

Here three cosines are combined: that of the two keys around an S-box, that of the words before and after the matrix
(`μ`), and that of the input and output columns (`ν`).
-/

namespace AESIndependence
open Equiv Real Setting

variable {σ : Setting} {γ : ℝ}

/-- The hypotheses of Theorem 7.5, with `γ` a lower bound on the spectral gaps of all S-boxes. -/
structure Setting.HasWordGap (σ : Setting) (γ : ℝ) : Prop where
  pos : 0 < γ
  le_one : γ ≤ 1
  le_gap : ∀ c i, γ ≤ spectralGap (σ.cipher.sbox c i)
  blocks : ∀ c, InvertibleBlocks (σ.cipher.mix c)
  connected : Connected σ.cipher.shuffle

namespace Setting.HasWordGap

/-- **Inequality (11.1)**, `κ ≥ γ (1 - μ) (1 - ν)`, and the cost of a halving that follows from it. -/
theorem halvesEvery (h : σ.HasWordGap γ) {μ ν c : ℝ} (matrix : ∀ c, MatrixCosLE (σ.cipher.mix c) μ)
    (columns : σ.ColumnsCosLE ν)
    (numbers : 0 < μ ∧ μ < 1 ∧ ν < 1 ∧ 0.6932 * (8 + 2 * ((1 - μ) * (1 - ν))) ≤ c * ((1 - μ) * (1 - ν))) :
    HalvesEvery σ.cipher.round σ.t (c / γ) := by
  obtain ⟨hμ, hμ', hν, hc⟩ := numbers
  have hγ := h.pos
  have gain := mul_pos (sub_pos.2 hμ') (sub_pos.2 hν)
  have word (c i) : Mixes [σ.cipher.sbox c i] σ.t (alternatingGroup σ.F) √(1 - γ) :=
    (mixes_of_spectralGap (σ.le_card (b := 2) (by linarith [σ.four_le_b])) _ _).mono (sqrt_nonneg _)
      (sqrt_le_sqrt (sub_le_sub_left (h.le_gap c i) 1))
  have pos : 0 < 1 - γ + γ * μ := by linarith [h.le_one, mul_pos hγ hμ]
  have le_one : 1 - γ + γ * μ ≤ 1 := by linarith [mul_lt_mul_of_pos_left hμ' hγ]
  have hα := sq_sqrt (sub_nonneg.2 h.le_one)
  have hΛ := sq_sqrt pos.le
  have boxes : σ.SuperBoxesMix √(1 - γ + γ * μ) := fun c =>
    mixes_superBox (word c) (fun _ => word _ _) (matrix c) (by linarith) hμ (sqrt_pos.2 pos) (by
      rw [hα, hΛ]
      linarith [mul_le_mul_of_nonneg_left ((sqrt_le_sqrt le_one).trans_eq sqrt_one) (mul_pos hγ hμ).le])
  refine (twoDivisions boxes columns (by linarith)).halvesEvery (mul_pos hγ gain) (by rw [hΛ]; linarith) ?_
  rw [← mul_assoc (c / γ), div_mul_cancel₀ c hγ.ne']
  linarith [mul_le_mul_of_nonneg_right h.le_one gain.le]

theorem four_bits (h : σ.HasWordGap γ) : HalvesEvery σ.cipher.round σ.t (890 / γ) := by
  have hq := σ.le_card σ.four_le_b
  have matrix c := matrixCosLE_four_bits σ.two_le_a hq (h.blocks c)
  obtain two | three := σ.two_le_a.eq_or_lt
  · exact h.halvesEvery (fun c => (matrix c).1) (columnsCosLE h.connected 4 hq 2 (.inr ⟨rfl, 1, two.symm⟩) 0.5469)
      (by norm_num)
  · exact h.halvesEvery (fun c => (matrix c).2 three) (columnsCosLE h.connected 4 hq 3 (.inl rfl) 0.7735) (by norm_num)

theorem ten_bits (h : σ.HasWordGap γ) (hb : 10 ≤ σ.b) : HalvesEvery σ.cipher.round σ.t (27 / γ) := by
  have hq := σ.le_card hb
  have matrix c := matrixCosLE_ten_bits σ.two_le_a hq (h.blocks c)
  obtain two | three := σ.two_le_a.eq_or_lt
  · exact h.halvesEvery (fun c => (matrix c).1) (columnsCosLE h.connected 32 hq 2 (.inr ⟨rfl, 1, two.symm⟩) 0.0639)
      (by norm_num)
  · exact h.halvesEvery (fun c => (matrix c).2 three) (columnsCosLE h.connected 32 hq 3 (.inl rfl) 0.0951) (by norm_num)

theorem ten_bits_of_fieldLinear (h : σ.HasWordGap γ) (hb : 10 ≤ σ.b) (linear : ∀ c, IsFieldLinear (σ.cipher.mix c)) :
    HalvesEvery σ.cipher.round σ.t (10 / γ) :=
  h.halvesEvery (fun c => matrixCosLE_ten_bits_of_fieldLinear σ.two_le_a (σ.le_card hb) (h.blocks c) (linear c))
    (columnsCosLE h.connected 32 (σ.le_card hb) 3 (.inl rfl) 0.0951) (by norm_num)

end Setting.HasWordGap

theorem mds_has_invertible_blocks : MDSHasInvertibleBlocks := fun _ _ _ _ _ ha h => h.invertibleBlocks ha

theorem gap_iff_generation : GapIffGeneration := fun F _ _ _ _ card hb _ =>
  have := charP_of_card_eq_prime_pow card
  spectralGap_pos_iff (Word.translations_even (F := F) (card ▸ Nat.pow_le_pow_right two_pos (i := 2) (by omega)))

theorem general_sboxes : GeneralSBoxes := fun σ S same blocks connected generation => by
  have even := Word.translations_even (σ.le_card (b := 2) (by linarith [σ.four_le_b]))
  have h : σ.HasWordGap (spectralGap S) :=
    ⟨(spectralGap_pos_iff even).2 generation, spectralGap_le_one even S, fun c i => by rw [same], blocks, connected⟩
  simp only [mul_div_right_comm _ σ.halvings]
  exact ⟨closeAfter h.four_bits, fun hb => closeAfter (h.ten_bits hb),
    fun hb linear => closeAfter (h.ten_bits_of_fieldLinear hb linear)⟩

theorem gap_of_inversion : GapOfInversion := fun F _ _ _ b card S hS => by
  have := charP_of_card_eq_prime_pow card
  refine ⟨fun hb => ?_, ?_⟩
  · rw [spectralGap_inversion (card ▸ Nat.pow_le_pow_right two_pos hb) hS, card, Nat.cast_pow, Nat.cast_ofNat]
  · rintro rfl
    exact spectralGap_inversion_small (by omega) (by omega) hS

/-- Three values have no cross-ratio, so on three inputs one inversion nearly mixes its byte. The cosine of the matrix
is 0.39 here and 0.3767 in the paper, and the recurrence in `Rounds/Halving` more than makes up for that. -/
theorem halvesEvery_three (ha : σ.a = 4) (hb : σ.b = 8) (ht : σ.t = 3)
    (sbox : ∀ c i, IsEquivalentToInversion (σ.cipher.sbox c i))
    (mix : ∀ c, IsFieldLinear (σ.cipher.mix c) ∧ InvertibleBlocks (σ.cipher.mix c))
    (connected : Connected σ.cipher.shuffle) : HalvesEvery σ.cipher.round σ.t 3.5 := by
  have hq : Fintype.card σ.F = 16 ^ 2 := by rw [σ.card_word, hb]; rfl
  have word (c i) : Mixes [σ.cipher.sbox c i] σ.t (alternatingGroup σ.F) 0.075 := by
    obtain ⟨A, B, u, v, hS⟩ := sbox c i
    rw [ht, show σ.cipher.sbox c i = addKey u * A.toEquiv * inversion σ.F * (addKey v * B.toEquiv) from Equiv.ext hS]
    refine (mixes_inversion_three.mono (by positivity) ?_).affine
      (mul_mem (Subgroup.le_normalizer (addKey_mem u)) (linear_normalizes A))
      (mul_mem (Subgroup.le_normalizer (addKey_mem v)) (linear_normalizes B))
    rw [hq, Nat.cast_pow, sqrt_sq (Nat.cast_nonneg _)]
    norm_num
  have boxes : σ.SuperBoxesMix 0.402 := fun c => mixes_superBox (word c) (fun _ => word _ _)
    (matrixCosLE_bytes (by omega) hq.ge (mix c).2 (mix c).1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine (twoDivisions boxes (columnsCosLE_bytes connected ha hb) (by norm_num)).halvesEvery_of_root (z := 0.82 ^ 2)
    (by norm_num) (by norm_num) (by norm_num) ?_
  rw [← rpow_two, ← rpow_mul (by norm_num), show (2 * 3.5 : ℝ) = (7 : ℕ) by norm_num, rpow_natCast]
  norm_num

theorem three_inputs : ThreeInputs := fun σ hm ha hb ht hs sbox mix connected =>
  (closeAfter (halvesEvery_three ha hb ht sbox mix connected)).mono (by norm_num [halvings, n, k, hm, ha, hb, ht, hs])

end AESIndependence
