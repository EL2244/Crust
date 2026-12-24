import RandomShortening.Statements
import RandomShortening.Fixed.Codes
import RandomShortening.Fixed.General

/-!
# The theorem, in the forms that the paper states

Each is a case of `Admissible.minorIsRandom`, or of its version for fresh rows. What is left is to check that its code
is admissible.
-/

namespace RandomShortening

open Complexity Filter Finset Module Real

variable {F ι : Type} [Field F] [Finite F] {n k₀ : ℕ} {g : ℝ}

/-! ## Balanced binary codes -/

private theorem four_le_logb (hn : Large n) (large : (ell n : ℝ) ^ 14 ≤ logb 2 k₀) : 4 * logb 2 n ≤ logb 2 k₀ := by
  have log : _ ≤ _ := hn
  have := le_self_pow₀ (by linarith [le_ell n] : (1 : ℝ) ≤ ell n) (by decide : 14 ≠ 0)
  linarith [le_ell n]

private theorem two_le_dimension (hn : Large n) (large : (ell n : ℝ) ^ 14 ≤ logb 2 k₀) : 2 ≤ k₀ := by
  have log : _ ≤ _ := hn
  have := four_le_logb hn large
  by_contra small
  obtain rfl | rfl : k₀ = 0 ∨ k₀ = 1 := by omega
  all_goals simp only [Nat.cast_zero, Nat.cast_one, logb_zero, logb_one] at this; linarith

/-- The dimension in Theorem 1.1 is above the one that the proof needs. -/
private theorem ell_pow_le_logb (hn : Large n) (large : (2 : ℝ) ^ (120 * logb 2 n) ^ 16 ≤ k₀) :
    (ell n : ℝ) ^ 14 ≤ logb 2 k₀ := by
  have log : _ ≤ _ := hn
  refine le_trans ?_ ((le_logb_iff_rpow_le one_lt_two ((rpow_pos_of_pos two_pos _).trans_le large)).2 large)
  calc (ell n : ℝ) ^ 14 ≤ (401 * logb 2 n) ^ 14 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn.ell_le 14
    _ = 401 ^ 14 * logb 2 n ^ 14 := mul_pow ..
    _ ≤ 120 ^ 16 * logb 2 n ^ 2 * logb 2 n ^ 14 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [log]) (pow_nonneg (by linarith) _)
    _ = _ := by ring

/-- A balanced code satisfies (4.1) as soon as `log k₀ ≥ ℓ¹⁴`. -/
theorem Balanced.admissible [Fintype ι] [Nonempty ι] {A : Matrix ι (Fin k₀) F2} (balanced : Balanced A) (hn : Large n)
    (large : (ell n : ℝ) ^ 14 ≤ logb 2 k₀) {forbidden : Finset ι} (few : 64 * #forbidden ≤ Fintype.card ι) :
    Admissible n (2 * logb 2 k₀) (allowedRow A forbidden) := by
  have k₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.2 (two_pos.trans_le (two_le_dimension hn large))
  have one_le : (1 : ℝ) ≤ ell n := Nat.one_le_cast.2 (by have := hn.ell_large; omega)
  have power {c : ℕ} (hc : c ≤ 14) : (ell n : ℝ) ^ c ≤ logb 2 k₀ := (pow_le_pow_right₀ one_le hc).trans large
  have card : Nat.card F2 = 2 := by simp
  refine ⟨smallBias_allowedRow (fun x hx => ?_) few, card.trans_le (Nat.le_self_pow (by have := hn.le; omega) 2),
    power (by decide), ?_, ?_⟩
  · rw [card, rpow_neg zero_le_two, mul_comm, rpow_mul zero_le_two, two_rpow_logb k₀_pos, rpow_two, ← one_div]
    exact BiasAtMost.fraction_of_zeros balanced x hx
  · rw [card, show Nat.clog 2 2 = 1 from Nat.clog_pow 2 1 one_lt_two, Nat.cast_one]
    linarith only [large, power (c := 6) (by decide)]
  · linarith only [four_le_logb hn large]

/-- Theorem 1.1 from the dimension that the proof needs. -/
theorem smallerDimensionSuffices : SmallerDimensionSuffices := by
  intro n hn k hk k₀ large ι _ _ A balanced J independent forbidden few
  replace large : (ell n : ℝ) ^ 14 ≤ logb 2 k₀ := by
    rwa [ell, Nat.cast_mul, Nat.cast_ofNat, ← natCeil_logb_natCast]
  rw [randomMinor_code]
  refine ((balanced.admissible hn large few).minorIsRandom hn hk le_rfl independent).statDist_le.trans (add_le_add ?_ ?_)
  · gcongr; norm_num
  · rw [show Nat.card F2 = 2 by simp, Nat.cast_ofNat, pow_succ]
    exact le_of_eq (by field_simp)

/-- **Theorem 1.1.** -/
theorem balancedCodesBecomeRandom : BalancedCodesBecomeRandom := fun n hn k hk k₀ large =>
  smallerDimensionSuffices n hn k hk k₀ <| by
    have := ell_pow_le_logb hn large
    rwa [ell, Nat.cast_mul, Nat.cast_ofNat, ← natCeil_logb_natCast] at this

/-- Different messages have different codewords in a balanced code. -/
theorem Balanced.injective [Fintype ι] [Nonempty ι] {A : Matrix ι (Fin k₀) F2} (balanced : Balanced A) (two : 2 ≤ k₀) :
    Function.Injective A.mulVecLin := (injective_iff_map_eq_zero _).2 fun x zero => by_contra fun hx => by
  have near := (abs_le.1 (BiasAtMost.fraction_of_zeros balanced x hx)).2
  rw [Law.pr_eq_one _ (E := fun i => A.mulVec x i = 0) (congrFun zero)] at near
  have : 1 / (k₀ : ℝ) ^ 2 ≤ 1 / 2 ^ 2 := by gcongr; exact_mod_cast two
  linarith

/-- Theorem 1.1 without the term `2⁻ᵏ`, when positions are drawn until dimension `k` is left. -/
theorem downToAnyDimension : DownToAnyDimension := by
  intro n hn k hk k₀ large ι _ _ A balanced J independent forbidden few
  replace large := ell_pow_le_logb hn large
  have injective := balanced.injective (two_le_dimension hn large)
  obtain ⟨arrives, random⟩ := (balanced.admissible hn large few).freshMinorIsRandom hn hk
  simp only [shortenBy_code, Law.map_map, restrict_subcode]
  refine ⟨fun C hC => ?_, (random n le_rfl _ independent).statDist_le⟩
  obtain ⟨U, hU, rfl⟩ := Law.mem_support_map.1 hC
  rw [LinearCode.dim, Submodule.finrank_map_of_injective injective, U.finrank_perp, Fintype.card_fin]
  exact Nat.sub_eq_of_eq_add' (arrives U hU).symm

/-! ## Any field -/

/-- The sizes of Theorem 4.1 are admissible, with a bit to spare. -/
theorem SmallBias.admissible {ν : Law (Fin k₀ → F)} (smallBias : SmallBias F (2 ^ (-g)) ν) (hn : Large n)
    (field : Nat.card F ≤ 2 ^ n) (dimension : (120 * logb 2 n) ^ 9 ≤ logb 2 k₀)
    (bias : (logb 2 k₀ + logb 2 (Nat.card F)) * (120 * logb 2 n) ^ 7 ≤ g + 1) : Admissible n g ν := by
  have log : _ ≤ _ := hn
  have a_nonneg : 0 ≤ logb 2 (Nat.card F) := logb_nonneg one_lt_two (Nat.one_le_cast.2 Nat.card_pos)
  have a_small := clog_two_lt_logb_add_one (Nat.card F)
  have power (e : ℕ) (he : (401 : ℝ) ^ e + 5 ≤ 120 ^ (e + 1) * (25 * 10 ^ 6)) (pos : e ≠ 0) :
      (ell n : ℝ) ^ e + 5 * logb 2 n ≤ (120 * logb 2 n) ^ (e + 1) :=
    have one_le := le_self_pow₀ (by linarith : 1 ≤ logb 2 n) pos
    calc _ ≤ (401 * logb 2 n) ^ e + 5 * logb 2 n ^ e :=
          add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) hn.ell_le e) (by linarith)
      _ = (401 ^ e + 5) * logb 2 n ^ e := by ring
      _ ≤ 120 ^ (e + 1) * logb 2 n * logb 2 n ^ e :=
          mul_le_mul_of_nonneg_right (he.trans (by gcongr)) (by linarith)
      _ = _ := by ring
  have κ_small := (power 8 (by norm_num) (by decide)).trans dimension
  have ratio := power 6 (by norm_num) (by decide)
  have h₈ : (0 : ℝ) ≤ ell n ^ 8 := by positivity
  have h₆ : (0 : ℝ) ≤ ell n ^ 6 := by positivity
  generalize (120 * logb 2 n) ^ 7 = X at bias ratio
  refine ⟨smallBias, field, by linarith, ?_, ?_⟩
  · have := mul_le_mul (a := (ell n : ℝ) ^ 8 + Nat.clog 2 (Nat.card F)) (b := logb 2 k₀ + logb 2 (Nat.card F) - 1)
      (c := ell n ^ 6) (d := X) (by linarith) (by linarith) h₆ (by linarith)
    linarith
  · have := mul_le_mul (a := 1) (b := logb 2 k₀ + logb 2 (Nat.card F)) (c := 4 * logb 2 n + 1) (d := X - 1)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

/-- **Theorem 4.1.** -/
theorem anyField : AnyField := by
  rintro n hn F _ _ _ rfl field k₀ g dimension bias P P₀ characters dense k hk n' hn' J independent
  have admissible := (smallBias_of_characters (F := F) characters dense).admissible hn field dimension
    (by linarith only [bias])
  exact (admissible.minorIsRandom hn hk hn' independent).statDist_le.trans (by gcongr; norm_num)

/-- Theorem 4.1 for a code. -/
theorem codesOverAnyField : CodesOverAnyField := by
  rintro n hn F _ _ _ rfl field k₀ dimension ι _ _ A zeros k hk n' hn' J independent forbidden few
  have k₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.2 <| Nat.pos_of_ne_zero fun zero => by
    rw [zero, Nat.cast_zero, logb_zero] at dimension
    exact dimension.not_gt (pow_pos (by linarith [show _ ≤ _ from hn]) _)
  have q_pos : (0 : ℝ) < Nat.card F := Nat.cast_pos.2 Nat.card_pos
  have smallBias : SmallBias F (2 ^ (-((logb 2 k₀ + logb 2 (Nat.card F)) * (120 * logb 2 n) ^ 7 - 1)))
      (allowedRow A forbidden) := by
    refine smallBias_allowedRow (fun x hx => (zeros x hx).trans_eq ?_) few
    rw [← logb_mul k₀_pos.ne' q_pos.ne', neg_sub, sub_eq_add_neg, ← mul_neg, rpow_add two_pos, rpow_one,
      rpow_mul zero_le_two, two_rpow_logb (mul_pos k₀_pos q_pos), mul_div_cancel_left₀ _ two_ne_zero]
  have admissible := smallBias.admissible hn field dimension (sub_add_cancel ..).ge
  rw [randomMinor_code]
  exact (admissible.minorIsRandom hn hk hn' independent).statDist_le.trans (by gcongr; norm_num)

/-- **Corollary 4.2.** Random kept rows are almost surely linearly independent. -/
theorem randomKeptRows : RandomKeptRows := by
  rintro n hn F _ _ _ rfl field k₀ g dimension bias P P₀ characters dense k hk n' hn'
  have := Fintype.ofFinite F
  have admissible := (smallBias_of_characters (F := F) characters dense).admissible hn field dimension
    (by linarith only [bias])
  obtain ⟨p, hN, hp⟩ := admissible.suitable hn
  have large : 100 * n ≤ k₀ := hn.mul_le_pow_four.trans (hN ▸ p.N_le_two_pow.trans hp.large)
  have dependent : (P₀.iid (Fin n')).pr (¬LinearIndependent F ·) ≤ 4 * (1 / (n : ℝ) ^ 4) := by
    have rare := hp.flat.pr_dependent_le (ι := Fin n') hp.β_nonneg ⊥ (room := n) (by simp [codim]; omega)
    refine ((Law.pr_mono _ fun J dependent => ?_).trans rare).trans ?_
    · rw [bot_sup_eq, finrank_bot, zero_add]
      exact fun rank => dependent (linearIndependent_iff_card_eq_finrank_span.2 rank.symm)
    · have := hp.mul_bias_le (b := n') (by omega)
      rw [hN, Nat.cast_pow] at this
      rw [Fintype.card_fin]
      linarith only [this, hn.half_pow_le]
  have close := Close.bind_of_bad (P₀.iid (Fin n')) (bad := (¬LinearIndependent F ·)) (by positivity) fun J independent =>
    admissible.minorIsRandom hn hk hn' (not_not.1 independent)
  rw [Law.bind_const] at close
  have n_large : (1000 : ℝ) ≤ n := by exact_mod_cast hn.le
  have : 4 * (1 / (n : ℝ) ^ 4) ≤ (100 * n) * (1 / (n : ℝ) ^ 4) := by gcongr; linarith
  rw [div_eq_mul_one_div 2 ((n : ℝ) ^ 2)]
  exact close.statDist_le.trans (by linarith only [dependent, this, hn.div_pow_four_le])

end RandomShortening
