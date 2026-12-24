import Vrf.Qrom.Proof.Samples.WitnessMean
/-! # What classical samples can tell -/
noncomputable section
namespace Vrf.Qrom.Samples.Witness
open Classical Common Quantum Finset
variable {X Y : Type} {r : ℕ}

theorem half_le [Fintype Y] (B : Bare X Y) (sim : (Fin r → Y) → PMF Bool) (ν ν' : PMF Y) {e : ℝ}
    (h : |guess sim ν - guess sim ν'| ≤ e) : (|truth B ν - truth B ν'| - e) / 2 ≤ errs B sim ν ν' := by
  have a := le_max_left |truth B ν - guess sim ν| |truth B ν' - guess sim ν'|
  have b := le_max_right |truth B ν - guess sim ν| |truth B ν' - guess sim ν'|
  have c := abs_sub_le (truth B ν) (guess sim ν) (truth B ν')
  have d := abs_sub_le (guess sim ν) (guess sim ν') (truth B ν')
  rw [abs_sub_comm (guess sim ν')] at d
  unfold errs; linarith
theorem unit (p : PMF Bool) : 0 ≤ (p true).toReal ∧ (p true).toReal ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one true)⟩
theorem rare : Rare := fun p r sim h0 h1 => by
  suffices h : _ from ⟨h, fun _ B => half_le B sim _ _ h⟩
  rw [guess_eq, guess_eq, ex_pure]
  let o : Fin r → Bool := fun _ => false
  let hit (s : Fin r → Bool) : ℝ := ∏ j, if s j then 0 else 1
  have e : ex (Fin r) (coin p) hit = (1 - p) ^ r := by
    refine (ex_prod (X := Fin r) (coin p) fun _ y => if y then 0 else 1).trans ?_; simp [coin_false h0 h1]
  have two (s) : (s = o ∧ hit s = 1) ∨ hit s = 0 := by
    by_cases h : ∃ j, s j
    · exact .inr (prod_eq_zero (mem_univ h.choose) (if_pos h.choose_spec))
    · obtain rfl : s = o := funext fun j => by simpa using fun a => h ⟨j, a⟩
      exact .inl ⟨rfl, by simp [hit, o]⟩
  have b := one_add_mul_le_pow (a := -p) (by linarith) r
  rw [← sub_eq_add_neg, ← e] at b
  have up := ex_mono (coin p) (F := fun s => (sim s true).toReal) (F' := fun s => (sim o true).toReal + 1 + -1 * hit s + 0 * 0) fun s => by
    have := unit (sim s); rcases two s with ⟨rfl, h⟩ | h <;> rw [h] <;> linarith [unit (sim o)]
  have lo := ex_mono (coin p) (F' := fun s => (sim s true).toReal) (F := fun s => (sim o true).toReal - 1 + 1 * hit s + 0 * 0) fun s => by
    have := unit (sim s); rcases two s with ⟨rfl, h⟩ | h <;> rw [h] <;> linarith [unit (sim o)]
  rw [ex_lin _ _ _ _ _ fun _ => 0] at up lo
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem faint : Faint := fun θ r sim h0 h1 => by
  have t (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (y) : (signs θ y).toReal = (1 + θ * sign y) / 2 := by
    cases y
    · rw [signs, coin_false (by linarith) (by linarith)]; simp [sign]; ring
    · rw [signs, coin_true (by linarith) (by linarith)]; simp [sign]
  let L (s : Fin r → Bool) : ℝ := ∏ j, (1 + θ * sign (s j))
  have ch (F : (Fin r → Bool) → ℝ) : ex (Fin r) (signs θ) F = ex (Fin r) (signs 0) fun s => L s * F s := by
    simp only [ex_def, t θ h0 h1, t 0 le_rfl zero_le_one, L, ← mul_assoc, ← prod_mul_distrib]
    exact sum_congr rfl fun s _ => congrArg (· * _) (prod_congr rfl fun _ _ => by ring)
  have one : ex (Fin r) (signs 0) L = 1 := by simpa [ex_const] using (ch fun _ => 1).symm
  have sq : ex (Fin r) (signs 0) (fun s => L s ^ 2) = (1 + θ ^ 2) ^ r := by
    simp only [L, ← prod_pow]
    rw [ex_prod _ fun _ y => (1 + θ * sign y) ^ 2]
    simp only [Fintype.sum_bool, t 0 le_rfl zero_le_one, sign, prod_const, card_univ, Fintype.card_fin]
    congr 1; simp; ring
  have g (ν) : 0 ≤ guess sim ν ∧ guess sim ν ≤ 1 := by rw [guess, mass_true]; exact unit _
  rcases le_total 1 (θ * √r) with c | c
  · exact (abs_le.2 ⟨by linarith [g (signs 0), g (signs θ)], by linarith [g (signs 0), g (signs θ)]⟩).trans c
  rcases (show 0 ≤ θ * √r by positivity).eq_or_lt with z | z
  · have : θ = 0 ∨ r = 0 := by simpa using z.symm
    rcases this with rfl | rfl
    · simp
    · simp [guess_eq, ex_def]
  have r2 : (θ * √r) ^ 2 = r * θ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), mul_comm]
  generalize θ * √r = τ at *
  have b : (1 + θ ^ 2) ^ r ≤ 1 + 2 * τ ^ 2 := by
    have a : (1 + θ ^ 2) ^ r ≤ Real.exp (τ ^ 2) := by
      rw [r2, Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (θ ^ 2)]) r
    have t1 : τ ^ 2 ≤ 1 := by nlinarith
    have := Real.norm_exp_sub_one_sub_id_le (x := τ ^ 2) (by rwa [Real.norm_eq_abs, abs_sq])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq] at this
    nlinarith [(abs_le.1 this).2, sq_nonneg τ]
  have key (σ : ℝ) (hσ : σ ^ 2 = 1) : σ * (guess sim (signs θ) - guess sim (signs 0)) ≤ τ := by
    have m := ex_mono (signs 0) (F := fun s => 0 + σ * (L s * (sim s true).toReal) + -σ * (sim s true).toReal)
      (F' := fun s => (τ / 4 + τ⁻¹ / 4 - σ / 2) + (σ / 2 - τ⁻¹ / 2) * L s + τ⁻¹ / 4 * L s ^ 2) fun s => by
        have u := unit (sim s)
        generalize (sim s true).toReal = φ at *
        have e : (σ * (φ - 1 / 2)) ^ 2 ≤ 1 / 4 := by rw [mul_pow, hσ]; nlinarith
        have : (L s - 1) * (σ * (φ - 1 / 2)) ≤ τ / 4 + τ⁻¹ / 4 * (L s - 1) ^ 2 := by
          generalize σ * (φ - 1 / 2) = e' at *
          refine le_of_mul_le_mul_left ?_ z
          rw [mul_add, ← mul_assoc τ (τ⁻¹ / 4), mul_div_assoc', mul_div_assoc', mul_inv_cancel₀ z.ne']
          nlinarith [sq_nonneg (L s - 1 - 2 * τ * e'), mul_le_mul_of_nonneg_left e (sq_nonneg τ)]
        linarith
    rw [ex_lin, ex_lin, ← ch, ← guess_eq, ← guess_eq, one, sq] at m
    have := mul_le_mul_of_nonneg_left b (show 0 ≤ τ⁻¹ / 4 by positivity)
    have : τ⁻¹ * τ ^ 2 = τ := by field_simp
    linarith
  exact abs_le.2 ⟨by linarith [key 1 (by norm_num)], by linarith [key (-1) (by norm_num)]⟩
end Vrf.Qrom.Samples.Witness
