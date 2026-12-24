import LearningDnf.NoisyParities.Reduction
import ThreeXors.Background.Translation.SolvingHintProblem
import ThreeXors.StandardLpn.HardnessOfHintProblem
import ThreeXors.StandardLpn.MajorityOfNoiseBits

/-! # The hint problem is hard: uniform points, by way of noisy parities (Section 9.1)

A formula is correlated with some parity, and a random projection turns this correlation into independent noise. So learning
parity with noise is hard, at a very small bias. A cipher built on noisy parities can encrypt its own key, which makes the
hint problem hard.

The paper tries every guess for the projection and estimates each advantage by sampling. We make one random guess, because a
distinguisher that works for each formula with a small probability is already impossible. We also keep the noise rate as it
comes, where the paper adds noise to reach a fixed rate. -/

noncomputable section
namespace LearningDnf
open Pke Filter Distinguishers NoisyParities

/-- **If formulas have pseudorandom labels at smooth points, then noisy parities are pseudorandom,** at some noise rate
whose bias is at least 1/(2N + 1). The level drops by a constant factor. -/
theorem noisy_parities_are_hard {N L B Q ℓ : ℕ} (d : HardLabels (IsDnf N) L) (smooth : d.Smooth B) (hN : N + 1 ≤ 2 ^ ℓ)
    (hB : B ≤ 2 ^ ℓ) (hQ : Q ≤ 2 ^ ℓ) (level : 9 * ℓ + 18 ≤ L) :
    ∃ (b : ℕ) (t : Fin (b + 1)), Biased N t ∧ lpn N Q t ≈[2 ^ ℓ, 1 / (2 ^ ℓ : ℕ)] unif _ := by
  have secure : 2 ^ 18 * (2 ^ ℓ) ^ 9 ≤ 2 ^ L := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have vectors : (2 : ℝ) ^ (8 + ℓ * 5) = 256 * ((2 ^ ℓ : ℕ) : ℝ) ^ 5 := by rw [pow_add, pow_mul]; norm_num
  have Y_pos := ℓ.two_pow_pos
  generalize 8 + ℓ * 5 = k at vectors
  generalize 2 ^ ℓ = Y at *
  have pos : (0 : ℝ) < Y := Nat.cast_pos.2 Y_pos
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (n := 16 * Y ^ 2) (by positivity)
  have rates : (b + 1 : ℝ) = 16 * Y ^ 2 := by exact_mod_cast hb.symm
  -- Suppose that each of the b + 1 noise rates has a distinguisher.
  refine ⟨b, by_contra fun easy => ?_⟩
  have attack (t : Fin (b + 1)) : ∃ A : _ → F2, HasCirc A Y ∧
      (Biased N t → 1 / (Y : ℝ) < |(lpn N Q t).pr (A · = 1) - (unif _).pr (A · = 1)|) := by
    by_contra! none
    exact easy ⟨t, (none (fun _ => 0) (IsProj.const _).hasCirc).1, fun A small => (none A small).2⟩
  choose A small breaks using attack
  -- Given the rate and the sign as advice, and a lucky projection, it recognizes the labels of any one formula.
  have works (ω) : ∃ g : Fin (b + 1) × F2, 1 / 2 ^ k / 2 ≤ (unif (Fin k → Example N)).pr fun u =>
      1 / (Y : ℝ) / 2 ≤ |advantage d (lpnTest (A g.1) g.2 u) ω| := by
    obtain ⟨t, c, σ, biased, lucky⟩ := projection_works (b := b) (k := k) (δ := 1 / (4 * Y ^ 2)) d smooth (by positivity)
      (by rw [rates, show (2 / (16 * Y ^ 2) : ℝ) = 1 / (4 * Y ^ 2) / 2 by field_simp; norm_num]
          nlinarith [sq_nonneg (1 / (4 * Y ^ 2) : ℝ)])
      (le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hB) (by norm_num))
        (le_of_eq (by rw [vectors]; field_simp; norm_num))) ω
    refine ⟨(t, c), lucky.trans (Law.pr_mono _ fun u close => ?_)⟩
    have loss : (Q : ℝ) * (1 / (4 * Y ^ 2)) ≤ 1 / Y / 4 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (by positivity)).trans (le_of_eq (by field_simp))
    linarith [advantage_lpnTest (A t) c close.1 close.2, breaks t biased]
  have powers (i : ℕ) (h : i ≤ 9) : Y ^ i ≤ Y ^ 9 := Nat.pow_le_pow_right Y_pos h
  have size : Y + Q * (N + 1) * (Q * (N + 1) + 2) ≤ 4 * Y ^ 9 := calc
    _ ≤ Y + Y * Y * (Y * Y + 2) := by gcongr
    _ ≤ _ := by linarith [powers 1 (by decide), powers 2 (by decide), powers 4 (by decide)]
  have impossible := advice_does_not_help d (fun (g : Fin (b + 1) × F2) (u : Fin k → Example N) =>
    (isTest_lpnTest g.2 (small g.1) u).mono size) (by linarith [powers 0 (by decide)])
    (by rw [Fintype.card_fin]; linarith [powers 1 (by decide), Nat.zero_le (Y ^ 9)]) (by positivity) works
  have tiny : (1 / 2 ^ L : ℝ) ≤ 1 / (2 ^ 18 * Y ^ 9) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast secure)
  have guesses : (Fintype.card (Fin (b + 1) × F2) : ℝ) = 16 * Y ^ 2 * 2 := by simp [rates]
  rw [vectors, guesses] at impossible
  have absurd : (4 : ℝ) * (1 / (8192 * Y ^ 7)) ≤ 3 * (1 / (8192 * Y ^ 7)) := calc
    _ = (1 / (256 * Y ^ 5) / 2 * (1 / Y / 2) ^ 2 : ℝ) := by field_simp; norm_num
    _ ≤ 16 * Y ^ 2 * 2 * (3 * (1 / (2 ^ 18 * Y ^ 9))) := impossible.trans (by gcongr)
    _ = _ := by field_simp; norm_num
  linarith [show (0 : ℝ) < 1 / (8192 * Y ^ 7) by positivity]

/-- **Lemma 9.1.** Noisy parities make the hint problem hard, even at so small a bias. -/
theorem hint_of_noisy_parities : ∃ c, ∀ {m u L b : ℕ} {t : Fin (b + 1)}, Biased (2 ^ m) t → c * (4 * m + 7) ≤ u →
    L + 2 * u + 2 ≤ 2 ^ m → lpn (2 ^ m) (2 ^ (2 * u)) t ≈[2 ^ (L + c), 1 / (2 ^ (L + c) : ℕ)] unif _ →
      Generic.HintIsHard u L := by
  obtain ⟨c, hint⟩ := Pke.GeneralProof.hintLpnSt
  refine ⟨c, fun {m u L b t} biased long low hard solved => ?_⟩
  -- The majority of about 64 N³ noise bits is almost surely 0.
  obtain ⟨J, hJ⟩ := Nat.exists_eq_succ_of_ne_zero (3 * m + 6).two_pow_pos.ne'
  have votes : 4 * (L + 2 * u + 2) * (2 * 2 ^ m + 1) ^ 2 ≤ J := by
    have one := m.two_pow_pos
    have cube : J + 1 = (2 ^ m) ^ 3 * 64 := hJ.symm.trans (by ring)
    calc _ ≤ 4 * 2 ^ m * (3 * 2 ^ m) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ J := by linarith [Nat.pow_pos (n := 3) one]
  have half : 2 * t.val ≤ b := by_contra fun h => by simp [Biased, show b + 1 - 2 * t.val = 0 by omega] at biased
  refine hint u m (2 ^ m) t b J (3 * m + 6) L hJ.symm (Pke.GeneralProof.vote_bias half ?_) le_rfl
    (le_of_eq_of_le (by ring) long) hard (LongLabels.hintSolved_back' solved)
  calc _ ≤ 4 * (L + 2 * u + 2) * ((b + 1 - 2 * t.val) * (2 * 2 ^ m + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left biased 2)
    _ = 4 * (L + 2 * u + 2) * (2 * 2 ^ m + 1) ^ 2 * (b + 1 - 2 * t.val) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ votes

/-- **Proposition 9.2.** -/
theorem hint_of_smooth_draws {γ γ' : ℝ} (h : SmoothDraws γ') (one_lt : 1 < γ) (γ_lt : γ < γ') : Hint γ := by
  obtain ⟨c, hint⟩ := hint_of_noisy_parities
  -- The formulas have 2^m variables, where m is a constant fraction of u.
  have linear : LowExp (fun u => u / (11 * c + 1)) 1 := LowExp.id.div_const one_pos (by omega)
  have available := (lowExp_floor_rpow (β := γ') (by linarith)).comp linear (by linarith) one_pos
  have wanted := upExp_floor_rpow (β := γ) (by linarith)
  have needed : UpExp (fun u : ℕ => 9 * (⌊(u : ℝ) ^ γ⌋₊ + c + 2 * u) + 18) γ := by growth
  filter_upwards [(linear.tendsto one_pos).eventually h, needed.eventually_le available (by linarith),
    needed.eventually_le_two_pow linear one_pos, linear.eventually_pos] with u draw level low m_pos
  have fraction := Nat.div_mul_le_self u (11 * c + 1)
  have m_le := Nat.div_le_self u (11 * c + 1)
  generalize u / (11 * c + 1) = m at *
  generalize ⌊(u : ℝ) ^ γ⌋₊ = L at *
  obtain ⟨d, smooth⟩ := draw
  obtain ⟨b, t, biased, hard⟩ := noisy_parities_are_hard (Q := 2 ^ (2 * u)) d.toHardLabels smooth
    (Nat.pow_lt_pow_right one_lt_two (by omega)) ((pow_mul 2 2 m).symm.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    (Nat.pow_le_pow_right two_pos (by omega)) level
  have lower : 2 ^ (L + c) ≤ 2 ^ (L + c + 2 * u) := Nat.pow_le_pow_right two_pos (by omega)
  exact hint biased (by nlinarith) (by omega)
    (hard.mono lower (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.2 lower)))

end LearningDnf
