import WorstCaseLpn.Background.Noise

/-! # Splitting a noise bit (Lemma 7.2)

One noisy copy of a bit can be turned into `r` copies with independent noise, if the bias is divided by `r`. The copies can stand
at any places among fresh noise. -/

noncomputable section
namespace WorstCaseLpn.Shares
open Complexity Cryptography Finset

variable {J T : Type} {r : ℕ} {β γ : ℝ}

/-- The subadditivity of `tanh`, for likelihood ratios. -/
theorem ratio_mul_le {p q b P Q a : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ha : 0 ≤ a)
    (h : (1 - b) * q ≤ (1 + b) * p) (H : (1 - a) * Q ≤ (1 + a) * P) : (1 - (b + a)) * (q * Q) ≤ (1 + (b + a)) * (p * P) := by
  rcases le_total 1 (b + a) with large | small
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hq hQ)).trans (by positivity)
  rcases le_total (q * Q) (p * P) with le | le
  · exact mul_le_mul (by linarith) le (by positivity) (by positivity)
  · linarith [mul_le_mul h H (mul_nonneg (by linarith) hQ) (by positivity), mul_le_mul_of_nonneg_left le (mul_nonneg hb ha)]

theorem ratio_prod_le (s : Finset T) {p q b : T → ℝ} (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t) (hb : ∀ t, 0 ≤ b t)
    (h : ∀ t, (1 - b t) * q t ≤ (1 + b t) * p t) :
    (1 - ∑ t ∈ s, b t) * ∏ t ∈ s, q t ≤ (1 + ∑ t ∈ s, b t) * ∏ t ∈ s, p t := by
  induction s using cons_induction with
  | empty => simp
  | cons t s new ih =>
    rw [sum_cons, prod_cons, prod_cons]
    exact ratio_mul_le (hp t) (hq t) (hb t) (prod_nonneg fun t _ => hp t) (prod_nonneg fun t _ => hq t)
      (sum_nonneg fun t _ => hb t) (h t) ih

variable [Fintype T]

/-- Flipping a few very noisy bits changes the probability of a string no more than flipping one bit of bias `β` would. -/
theorem mass_flipped_le (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) {d : T → F2} (few : hammingNorm d * γ ≤ β) (z : T → F2) :
    (1 - β) * (noise T γ).mass (d + z) ≤ (1 + β) * (noise T γ).mass z := by
  have ratio := ratio_prod_le univ (p := fun t => (bernoulliBit ((1 - γ) / 2)).mass (z t))
    (q := fun t => (bernoulliBit ((1 - γ) / 2)).mass ((d + z) t)) (b := fun t => if d t ≠ 0 then γ else 0)
    (fun _ => Law.mass_nonneg _ _) (fun _ => Law.mass_nonneg _ _) (fun _ => by split_ifs <;> linarith) fun t => by
      simp only [mass_bernoulliBit (p := (1 - γ) / 2) (by linarith) (by linarith)]
      by_cases kept : d t = 0
      · simp [kept]
      · rw [ite_eq_left kept]
        split_ifs <;> nlinarith
  rw [← Law.mass_pi (fun _ : T => bernoulliBit _), ← Law.mass_pi (fun _ : T => bernoulliBit _), ← sum_filter, sum_const,
    nsmul_eq_mul] at ratio
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left few 1) (Law.mass_nonneg _ _)).trans
    (ratio.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl few) (Law.mass_nonneg _ _)))

/-- **Lemma 7.2.** One noise bit `e` is put at the ones of `d`, of which there are at most `r`. Adding a suitable random string,
which is independent of `e`, turns this into independent noise of bias `β / r`. -/
theorem split_bit (β0 : 0 < β) (β1 : β ≤ 1) (r0 : 0 < r) {d : T → F2} (few : hammingNorm d ≤ r) :
    ∃ F : Law (T → F2), ((bernoulliBit ((1 - β) / 2)).bind fun e => F.map (e • d + ·)) = noise T (β / r) := by
  classical
  have one : (1 : ℝ) ≤ r := by exact_mod_cast r0
  have flipped := mass_flipped_le (β := β) (γ := β / r) (d := d) (by positivity) ((div_le_self β0.le one).trans β1)
    (calc hammingNorm d * (β / r) ≤ r * (β / r) := by gcongr
      _ = β := by field_simp)
  generalize noise T (β / r) = target at flipped
  have total : ∑ z, target.mass (d + z) = 1 := (Equiv.sum_comp (Equiv.addLeft d) target.mass).trans target.sum_mass
  obtain ⟨F, mass⟩ : ∃ F : Law (T → F2), ∀ z, F.mass z = ((1 + β) * target.mass z - (1 - β) * target.mass (d + z)) / (2 * β) :=
    ⟨_, Law.mass_ofMass _ (fun z => div_nonneg (sub_nonneg.2 (flipped z)) (by positivity)) <| by
      rw [← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum, total, target.sum_mass, div_eq_one_iff_eq (by positivity)]
      ring⟩
  have moved (c z : T → F2) : (F.map (c + ·)).mass z = F.mass (c + z) := by
    simpa only [LinearBits.add_add_cancel_left] using F.mass_map_of_injective (add_right_injective c) (c + z)
  refine ⟨F, Law.ext_mass fun z => ?_⟩
  rw [Law.mass_bind, ex_bernoulliBit (by linarith) (by linarith), moved, moved, one_smul, zero_smul, zero_add, mass, mass,
    LinearBits.add_add_cancel_left]
  field_simp
  ring

/-- The same for many noise bits at once. The place `t` holds the bit `source t` if `d t = 1`, and no bit is used more than `r`
times. -/
theorem split_noise [Fintype J] [DecidableEq J] (β0 : 0 < β) (β1 : β ≤ 1) (r0 : 0 < r) {source : T → J} {d : T → F2}
    (few : ∀ j, #{t | source t = j ∧ d t ≠ 0} ≤ r) :
    ∃ F : Law (T → F2), (F.bind fun f => (noise J β).map fun e t => e (source t) * d t + f t) = noise T (β / r) := by
  choose F split using fun j =>
    split_bit β0 β1 r0 (d := fun t => if source t = j then d t else 0) (by simpa [hammingNorm] using few j)
  have own : ((Law.pi fun _ : J => noise T (β / r)).map fun ν t => ν (source t) t) = noise T (β / r) := by
    refine Eq.trans ?_ (noise_comp (f := fun t => (source t, t)) fun _ _ same => congrArg Prod.snd same)
    rw [show noise (J × T) (β / r) = _ from Law.pi_uncurry _]
    rfl
  refine ⟨(Law.pi F).map fun f t => f (source t) t, Eq.trans ?_ own⟩
  rw [← funext split, Law.pi_bind]
  simp only [Law.pi_map, Law.bind_map, Law.map_map, Law.map_bind, Pi.add_apply, Pi.smul_apply, ite_true, smul_eq_mul]
  exact Law.bind_comm _ _ _

end WorstCaseLpn.Shares
