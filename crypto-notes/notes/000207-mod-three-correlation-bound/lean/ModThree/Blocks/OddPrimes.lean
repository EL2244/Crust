import ModThree.Blocks.Majority
import ModThree.Frequencies.Three

/-! # Parity modulo an odd prime (Theorem 5.2 and Proposition 5.3) -/

noncomputable section

namespace ModThree

open Finset Real
open scoped BigOperators

variable {p d n k : ℕ}

/-- Jordan's inequality. -/
theorem two_div_le_sin {t : ℝ} (two_le : 2 ≤ t) : 2 / t ≤ sin (π / t) :=
  le_of_eq_of_le (div_mul_div_cancel₀ pi_ne_zero).symm
    (mul_le_sin (div_pos pi_pos (by linarith)).le (div_le_div_of_nonneg_left pi_pos.le two_pos two_le))

/-- The gain from a block with `r(f) ≥ 0.42` outweighs the loss from blending. -/
theorem gain_outweighs_loss (two_le : 2 ≤ p) : 1 / cos (π / (2 * p)) * decay p 0.42 ∈ Set.Icc 0 (exp (-1 / p ^ 2)) := by
  have two_le' : (2 : ℝ) ≤ p := by exact_mod_cast two_le
  have pos : 0 < cos (π / (2 * p)) := cos_pos_of_le_one (angle_small (by linarith))
  refine ⟨mul_nonneg (by positivity) (decay_nonneg two_le (by norm_num)), ?_⟩
  have jordan := pow_le_pow_left₀ (div_nonneg two_pos.le (by linarith)) (two_div_le_sin (t := 2 * p) (by linarith)) 2
  rw [decay, show π / p = 2 * (π / (2 * p)) by ring, cos_two_mul]
  rw [sin_sq] at jordan
  have le_one := cos_le_one (π / (2 * p))
  generalize cos (π / (2 * p)) = c at *
  calc _ ≤ c ^ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ pos]
        nlinarith only [mul_nonneg (sub_nonneg.2 le_one) (by nlinarith only [pos, le_one] : 0 ≤ 0.68 + 0.68 * c - c ^ 2)]
    _ ≤ -1 / p ^ 2 + 1 := by linear_combination jordan
    _ ≤ _ := add_one_le_exp _

section
variable [prime : Fact p.Prime]

/-- On `k` blocks of `100 (d + 1)² + 1` bits, the correlation with parity is at most `(p - 1) exp (-k / p²)`. The sign of
each block's parity `f` is a blend of two functions `ζ^(cf)`, and Theorem 5.1 applies to every term of the product. -/
theorem parity_on_blocks (odd : Odd p) {P : ((Σ _ : Fin k, Fin (100 * (d + 1) ^ 2 + 1)) → Bool) → ZMod p}
    (hP : HasCubeDegreeLE P d) :
    ‖𝔼 x, e (weight x / 2) * ZMod.stdAddChar (P x)‖ ≤ (p - 1) * exp (-k / p ^ 2) := by
  obtain ⟨m, hm⟩ := odd
  have two_le := prime.out.two_le
  have two_le' : (2 : ℝ) ≤ p := by exact_mod_cast two_le
  have unit (c : ℕ) (pos : 0 < c) (lt : c < p) : (c : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).1 (Nat.not_dvd_of_pos_of_lt pos lt)
  have gains : 0.42 ≤ gain (ZMod p) (d + 1) (parity (ι := Fin (100 * (d + 1) ^ 2 + 1))) := by
    refine le_trans ?_ (le_gain_parity (by simpa using unit 2 two_pos (by omega)) ⟨50 * (d + 1) ^ 2, by simp; ring⟩ _)
    have root : 10 * (d + 1 : ℕ) ≤ √(100 * (d + 1) ^ 2 + 1 : ℕ) := le_sqrt_of_sq_le (by push_cast; linarith)
    rw [Fintype.card_fin, le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  have blend := blending (φ := 1 / 2) (δ := 0) (h := 1 / (2 * p)) (M := (p - 1) * decay p 0.42 ^ k)
    (fun x => ZMod.stdAddChar (P x)) (fun i x => parity (block i x)) (one_div_pos.2 (by linarith))
    (one_div_lt_one_div_of_lt two_pos (by linarith)) (by rw [abs_zero]; positivity) fun s => by
      have frequency (s b : Bool) :
          e ((1 / 2 + sign s * (1 / (2 * p))) * bit b) = ZMod.stdAddChar ((m + bit !s : ℕ) * bit b : ZMod p) := by
        rw [show ((m + bit !s : ℕ) * bit b : ZMod p) = ((m + bit !s) * bit b : ℤ) by simp, stdAddChar_intCast]
        congr 1
        have : (p : ℝ) = 2 * m + 1 := by exact_mod_cast hm
        cases s <;> cases b <;> simp <;> field_simp <;> linarith
      have nonzero (i) := unit (m + bit !s i) (by omega) (by cases s i <;> simp <;> omega)
      simpa only [e_sum, frequency, AddChar.map_add_eq_mul, AddChar.map_sum_eq_prod, prod_const, card_univ, Fintype.card_fin]
        using norm_character_blocks_le (fun _ => parity) nonzero (fun _ => gains) hP
  have signs (x : (Σ _ : Fin k, Fin (100 * (d + 1) ^ 2 + 1)) → Bool) :
      e (weight x / 2) = e (∑ i, (1 / 2 + 0) * bit (parity (block i x))) := by
    rw [weight_eq_sum_blocks, Nat.cast_sum, sum_div, e_sum, e_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [e_natCast_div_two, ← sign_parity]
    cases parity (block i x) <;> simp [← e_half]
  simp only [signs, mul_comm (e _)]
  obtain ⟨nonneg, small⟩ := gain_outweighs_loss two_le
  calc _ ≤ _ := blend
    _ = (p - 1) * (1 / cos (π / (2 * p)) * decay p 0.42) ^ k := by
      rw [mul_zero, cos_zero, mul_one_div, mul_pow, mul_left_comm, Fintype.card_fin]
    _ ≤ (p - 1) * exp (-1 / p ^ 2) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg small k) (by linarith)
    _ = _ := by rw [← exp_nat_mul]; ring_nf

/-- The first claim of Theorem 5.2. -/
theorem correlation_modulo_le {P : (Fin n → Bool) → ZMod p} (hP : HasCubeDegreeLE P d) :
    ‖𝔼 x, e (weight x / if p = 2 then 3 else 2) * ZMod.stdAddChar (P x)‖ ≤
      p * exp (-(n / (101 * (d + 1) ^ 2) : ℕ) / p ^ 2) := by
  have room := Nat.div_mul_le_self n (101 * (d + 1) ^ 2)
  generalize n / (101 * (d + 1) ^ 2) = k at *
  split_ifs with two
  · subst two
    simp only [stdAddChar_two, mul_comm (e _), ← one_div_mul_eq_div (3 : ℝ) (weight _), ← correlation_eq]
    refine (correlation_le_exp d.succ_pos (hP.mono d.le_succ)).trans <|
      (exp_le_exp.2 ?_).trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
    have : (101 * k : ℝ) ≤ n / (d.succ : ℕ) ^ 2 := (le_div_iff₀ (by positivity)).2 (by exact_mod_cast by linarith)
    rw [Nat.cast_ofNat]
    linarith [k.cast_nonneg (α := ℝ)]
  · -- Take `k` blocks and fix the other bits.
    obtain ⟨m, ⟨split⟩⟩ := exists_split (ι := Fin n) (κ := Σ _ : Fin k, Fin (100 * (d + 1) ^ 2 + 1)) <| by
      simpa using le_trans (Nat.mul_le_mul_left k (by have := Nat.pow_pos (n := 2) d.add_one_pos; omega)) room
    rw [expect_splice split]
    refine norm_expect_le_of_forall_le fun z => ?_
    simp only [weight_splice, Nat.cast_add, add_div, e_add, mul_assoc, ← mul_expect, norm_mul, norm_e, one_mul]
    exact (parity_on_blocks (prime.out.odd_of_ne_two two) (degree_splice hP split z)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

end

/-- **Theorem 5.2.** For the last claim, `(ζ - 1) P = ζ^P - ζ^0` and `|ζ - 1| ≥ 4 / p`. -/
theorem correlation_modulo_prime : CorrelationModuloPrime := by
  intro p prime n d q ε
  refine ⟨fun P => correlation_modulo_le, fun P hP => ?_⟩
  have two_le : (2 : ℝ) ≤ p := by exact_mod_cast prime.out.two_le
  have chord : 2 * (2 / p) ≤ ‖ZMod.stdAddChar (1 : ZMod p) - 1‖ := by
    rw [← Int.cast_one (R := ZMod p), stdAddChar_intCast, norm_e_sub_one, Int.cast_one, mul_one_div]
    linarith [two_div_le_sin two_le, le_abs_self (sin (π / p))]
  have both : ‖(ZMod.stdAddChar (1 : ZMod p) - 1) * 𝔼 x, e (weight x / q) * bit (P x)‖ ≤ ε + ε := by
    rw [mul_expect, expect_congr rfl (g := fun x => e (weight x / q) * ZMod.stdAddChar (bit (P x) : ZMod p) -
      e (weight x / q) * ZMod.stdAddChar (0 : ZMod p)) fun x _ => by cases P x <;> simp; ring, expect_sub_distrib]
    exact (norm_sub_le _ _).trans (add_le_add (correlation_modulo_le hP) (correlation_modulo_le (.const 0)))
  have := (mul_le_mul_of_nonneg_right chord (norm_nonneg _)).trans ((norm_mul _ _).ge.trans both)
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at this
  linarith

/-- For an odd `Q`, count modulo `Q`, and answer with the parity that is more likely for that residue. -/
theorem exists_guess_of_parity {Q : ℕ} (odd : Odd Q) (n : ℕ) : ∃ guess : ℕ → Bool,
    1 / 2 + cos (π / (2 * Q)) ^ n / 2 ≤ dens {x : Fin n → Bool | guess (weight x % Q) = parity x} := by
  obtain ⟨m, hm⟩ := odd
  -- The excess of even over odd weights in the residue class `r`.
  let excess (r : ℕ) : ℝ := 𝔼 x : Fin n → Bool, if weight x % Q = r then bitSign (parity x) else 0
  have by_residue (g : ℕ → ℂ) :
      𝔼 x : Fin n → Bool, g (weight x % Q) * bitSign (parity x) = ∑ r ∈ range Q, g r * excess r := by
    simp only [excess, Complex.ofReal_expect, mul_expect, ← expect_sum_comm]
    exact expect_congr rfl fun x _ => by simp [apply_ite Complex.ofReal, Nat.mod_lt _ (by omega : 0 < Q)]
  refine ⟨fun r => excess r < 0, ?_⟩
  have advantage : 2 * dens {x : Fin n → Bool | decide (excess (weight x % Q) < 0) = parity x} - 1 =
      ∑ r ∈ range Q, |excess r| := by
    have absolute (t : ℝ) : bitSign (decide (t < 0)) * t = |t| := by
      rcases lt_or_ge t 0 with h | h
      · simp [h, abs_of_neg h]
      · simp [h.not_gt, abs_of_nonneg h]
    rw [← expect_bitSign_mul]
    simpa only [← Complex.ofReal_mul, ← Complex.ofReal_expect, ← Complex.ofReal_sum, Complex.ofReal_inj, absolute] using
      by_residue fun r => bitSign (decide (excess r < 0))
  -- With `Q = 2m + 1`, the frequency `(m + 1) / Q` misses `1 / 2` by only `1 / 2Q`.
  have wave (x : Fin n → Bool) :
      e ((m + 1) / Q * (weight x % Q : ℕ)) * bitSign (parity x) = e (1 / (2 * Q) * weight x) := by
    rw [show ((bitSign (parity x) : ℝ) : ℂ) = sign (parity x) by cases parity x <;> simp, sign_parity,
      ← e_natCast_div_two, ← e_add]
    have division : (weight x % Q : ℕ) = (weight x - Q * (weight x / Q : ℕ) : ℝ) :=
      eq_sub_of_add_eq (by exact_mod_cast Nat.mod_add_div _ _)
    generalize weight x / Q = t at division
    rw [division, show (Q : ℝ) = 2 * m + 1 by exact_mod_cast hm]
    exact e_congr (weight x - (m + 1) * t) (by push_cast; field)
  have bound := (congrArg norm (by_residue fun r => e ((m + 1) / Q * r))).trans_le (norm_sum_le _ _)
  simp only [wave, norm_mean_wave, norm_mul, norm_e, one_mul, Complex.norm_real, norm_eq_abs, mul_one_div, Fintype.card_fin,
    ← abs_pow] at bound
  linarith [le_abs_self (cos (π / (2 * Q)) ^ n)]

/-- **Proposition 5.3.** Modulo `p`, counting modulo `Q = pᵃ` takes degree less than `Q`. -/
theorem advantage_for_parity : AdvantageForParity := fun p a Q n prime odd pos power => by
  constructor
  · have := Fact.mk prime
    subst power
    obtain ⟨guess, good⟩ := exists_guess_of_parity (odd.pow (n := a)) n
    exact ⟨_, countsModulo_comp _ guess, (countsModulo_comp _ fun r => bit (guess r)).degree, good⟩
  have two_le : 2 ≤ Q := power ▸ Nat.one_lt_pow (by omega) prime.one_lt
  have constant : π ^ 2 / 4 ≤ 4 * log 2 := by numerical
  calc _ = exp (-(4 * log 2 * (n / Q ^ 2)) - log 2) := by rw [rpow_def_of_pos two_pos]; ring_nf
    _ ≤ exp (-(π ^ 2 / 4 * (n / Q ^ 2)) - log 2) := by gcongr
    _ = exp (-(π / (2 * Q)) ^ 2) ^ n / 2 := by rw [exp_sub, exp_log two_pos, ← exp_nat_mul]; ring_nf
    _ ≤ _ := by gcongr; exact exp_le_cos (angle_small (by norm_cast; omega))

end ModThree
