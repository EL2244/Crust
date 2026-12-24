import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Entropy.Shannon
import Shared.Probability.LeftoverHash

/-! # Hashing turns entropy into statistical distance

A sample `w` is drawn and `Z w` is revealed. Repeat this `k` times, and hash all the samples together to `k n` bits. If each
sample keeps more than `n` bits of entropy, the hash value is almost uniform, even given the key and all that was revealed. If
each keeps fewer than `n`, the hash value lies in a small set that can be worked out from these. The repetition is there to
make almost every outcome about as likely as the entropy suggests. -/

noncomputable section
namespace Cryptography.EntropyHashing
open Real

variable {W K β γ ι : Type*} [Fintype β] [Nonempty β] [Fintype ι]

/-- The probability of `w` given `Z w`. -/
def condMass (μ : Law W) (Z : W → γ) (w : W) : ℝ := μ.mass w / μ.pr (Z · = Z w)

/-- How far the hash value of `w` is from uniform, given the key and `Z w`. -/
def bias (κ : Law K) (h : K → W → β) (μ : Law W) (Z : W → γ) : ℝ :=
  statDist (κ.bind fun k => μ.map fun w => (k, Z w, h k w)) (κ.prod ((μ.map Z).prod (unif β)))

/-! ## Hashing one sample -/

section
variable (κ : Law K) (h : K → W → β) (μ : Law W) (Z : W → γ) {p δ : ℝ}

/-- Likely outcomes are few, and so are their hash values. -/
theorem le_bias (pos : 0 < p) : μ.pr (p ≤ condMass μ Z ·) - 1 / (p * Fintype.card β) ≤ bias κ h μ Z := by
  classical
  let likely (z : γ) := μ.support.filter fun w => Z w = z ∧ p ≤ condMass μ Z w
  have few (z : γ) : (likely z).card * p ≤ 1 := calc
    (likely z).card * p = ∑ _w ∈ likely z, p := by simp
    _ ≤ ∑ w ∈ likely z, μ.mass w / μ.pr (Z · = z) := Finset.sum_le_sum fun w hw => by
      obtain ⟨-, rfl, le⟩ := Finset.mem_filter.1 hw
      exact le
    _ ≤ 1 := by
      rw [← Finset.sum_div, ← μ.pr_mem]
      exact div_le_one_of_le₀ (μ.pr_mono fun w hw => (Finset.mem_filter.1 hw).2.1) (μ.pr_nonneg _)
  let test (x : K × γ × β) : Prop := x.2.2 ∈ (likely x.2.1).image (h x.1)
  have real : μ.pr (p ≤ condMass μ Z ·) ≤ (κ.bind fun k => μ.map fun w => (k, Z w, h k w)).pr test :=
    κ.const_le_ex (φ := fun k => μ.pr fun w => test (k, Z w, h k w)) fun k =>
      μ.pr_mono_support fun w hw le => Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hw, rfl, le⟩)
  have ideal : (κ.prod ((μ.map Z).prod (unif β))).pr test ≤ 1 / (p * Fintype.card β) := by
    simp only [Law.pr_prod]
    refine κ.ex_le_const fun k => (μ.map Z).ex_le_const fun z => (pr_unif_mem ((likely z).image (h k))).trans_le ?_
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((Nat.cast_le.2 Finset.card_image_le).trans ((le_div_iff₀ pos).2 (few z)))
      (Nat.cast_nonneg _)
  exact ((sub_le_sub real ideal).trans (le_abs_self _)).trans (close_statDist _ _ test)

/-- An unlikely outcome is rarely guessed. -/
theorem pr_guess_unlikely_le (nonneg : 0 ≤ p) (g : γ → W) : (μ.pr fun w => condMass μ Z w ≤ p ∧ g (Z w) = w) ≤ p := by
  rw [← congrArg (Law.pr · fun w => condMass μ Z w ≤ p ∧ g (Z w) = w) (μ.map_bind_cond Z), Law.pr_bind]
  refine (μ.map Z).ex_le_const_support fun z hz => ?_
  rw [Law.pr_cond (show 0 < μ.pr (Z · = z) from Law.mass_pos hz)]
  by_cases good : Z (g z) = z ∧ condMass μ Z (g z) ≤ p
  · refine le_trans ?_ good.2
    rw [condMass, good.1]
    exact div_le_div_of_nonneg_right (μ.pr_mono fun w ⟨hz, _, hw⟩ => hz ▸ hw.symm) (μ.pr_nonneg _)
  · rwa [μ.pr_eq_zero (E := fun w => Z w = z ∧ condMass μ Z w ≤ p ∧ g (Z w) = w)
      fun w ⟨hz, le, hw⟩ => good (by rw [← hz, hw]; exact ⟨rfl, le⟩), zero_div]

/-- The leftover hash lemma, for a law whose outcomes are mostly unlikely. -/
theorem bias_le (universal : (κ.map h).IsUniversalHash) (nonneg : 0 ≤ p) (half : δ ≤ 1 / 2)
    (mostly : 1 - δ ≤ μ.pr (condMass μ Z · ≤ p)) : bias κ h μ Z ≤ δ + √(Fintype.card β * (2 * p)) / 2 + δ := by
  have near : Close δ μ (μ.cond (condMass μ Z · ≤ p)) := (close_cond μ _).mono (by rw [μ.pr_not]; linarith)
  have pos : 0 < μ.pr (condMass μ Z · ≤ p) := by linarith
  have hashed := leftover_hash_given universal (μ.cond (condMass μ Z · ≤ p)) (fun w => w) Z (p := 2 * p) fun g => by
    rw [Law.pr_cond pos, div_le_iff₀ pos]
    exact (pr_guess_unlikely_le μ Z nonneg g).trans (by nlinarith)
  exact (((Close.bind κ fun k => near.map fun w => (k, Z w, h k w)).trans hashed).trans
    (((Close.refl κ).prod ((near.symm.map Z).prod (Close.refl (unif β)))).mono (by simp))).statDist_le

end

/-! ## Flattening -/

variable {μ : Law W} (Z : W → γ) {B u n : ℕ}

theorem condMass_pos {w : W} (h : w ∈ μ.support) : 0 < condMass μ Z w := div_pos (Law.mass_pos h) (Law.pr_fiber_pos Z h)

theorem condMass_iid (w : ι → W) : condMass (μ.iid ι) (fun w i => Z (w i)) w = ∏ i, condMass μ Z (w i) := by
  simp only [condMass, Finset.prod_div_distrib, Law.mass_pi, funext_iff]
  rw [Law.pr_pi_forall (fun _ => μ) fun i x => Z x = Z (w i)]

theorem ex_logb_condMass : (μ.ex fun w => logb 2 (condMass μ Z w)) = (μ.map Z).entropy - μ.entropy := by
  rw [Law.entropy_map_eq_ex, Law.entropy, ← μ.ex_sub]
  refine μ.ex_congr_support fun w h => ?_
  rw [condMass, logb_div (Law.mass_pos h).ne' (Law.pr_fiber_pos Z h).ne']
  ring

theorem logb_condMass_bounds (heavy : ∀ w ∈ μ.support, 1 / 2 ^ B ≤ μ.mass w) (w : W) (h : w ∈ μ.support) :
    -(B : ℝ) ≤ logb 2 (condMass μ Z w) ∧ logb 2 (condMass μ Z w) ≤ 0 := by
  refine ⟨(le_logb_iff_rpow_le one_lt_two (condMass_pos Z h)).2 ?_, logb_nonpos one_lt_two (condMass_pos Z h).le
    (div_le_one_of_le₀ (μ.mass_le_pr (E := (Z · = Z w)) rfl) (μ.pr_nonneg _))⟩
  rw [rpow_neg zero_le_two, rpow_natCast, ← one_div]
  exact (heavy w h).trans ((le_div_iff₀ (Law.pr_fiber_pos Z h)).2 (mul_le_of_le_one_right (μ.mass_nonneg w) (μ.pr_le_one _)))

theorem logb_condMass_iid {w : ι → W} (h : w ∈ (μ.iid ι).support) :
    logb 2 (condMass (μ.iid ι) (fun w i => Z (w i)) w) = ∑ i, logb 2 (condMass μ Z (w i)) := by
  rw [condMass_iid, logb_prod _ _ fun i _ => (condMass_pos Z (Law.mem_support_pi.1 h i)).ne']

/-- With `2 * slack B u` samples, each of probability at least `2⁻ᴮ`, the logarithm of the probability of the outcome is within
`slack B u` of its mean, except with probability `2⁻ᵘ / 4` on each side. -/
def slack (B u : ℕ) : ℕ := B * B * (u + 2)

theorem hoeffding_bound_le (two : 2 ≤ B) (copies : Fintype.card ι = 2 * slack B u) :
    exp (-(2 * (slack B u : ℝ) ^ 2 / ∑ _i : ι, (0 - -(B : ℝ)) ^ 2)) ≤ 1 / 2 ^ (u + 2) := by
  have pos : (0 : ℝ) < B := by exact_mod_cast zero_lt_two.trans_le two
  have exponent : 2 * (slack B u : ℝ) ^ 2 / ∑ _i : ι, (0 - -(B : ℝ)) ^ 2 = (u + 2 : ℕ) * 1 := by
    simp only [Finset.sum_const, Finset.card_univ, copies, slack, nsmul_eq_mul, zero_sub, neg_neg]
    push_cast
    rw [div_eq_iff (by positivity)]
    ring
  rw [exponent, exp_neg, exp_nat_mul, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp 1]) _)

theorem inv_two_pow_slack_le (two : 2 ≤ B) (u : ℕ) : (1 : ℝ) / 2 ^ slack B u ≤ (1 / 2 ^ (u + 2)) ^ 2 := by
  rw [div_pow, one_pow, ← pow_mul, mul_comm]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (two.trans (Nat.le_mul_self B))))

theorem quarter_bounds (u : ℕ) :
    (0 : ℝ) < 1 / 2 ^ (u + 2) ∧ (1 : ℝ) / 2 ^ (u + 2) ≤ 1 / 4 ∧ (1 : ℝ) / 2 ^ u = 4 * (1 / 2 ^ (u + 2)) := by
  have one : (1 : ℝ) ≤ 2 ^ u := one_le_pow₀ one_le_two
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by rw [pow_add]; linarith), ?_⟩
  rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ## Hashing many samples -/

variable (κ : Law K) (h : K → (ι → W) → β) (two : 2 ≤ B) (heavy : ∀ w ∈ μ.support, 1 / 2 ^ B ≤ μ.mass w)
  (copies : Fintype.card ι = 2 * slack B u) (range : Fintype.card β = 2 ^ (Fintype.card ι * n))
include two heavy copies range

/-- With at most `n - 1` bits of entropy left in each sample, the hash value is far from uniform. -/
theorem far_of_entropy_le (low : μ.entropy - (μ.map Z).entropy ≤ n - 1) :
    1 - 1 / 2 ^ u ≤ bias κ h (μ.iid ι) fun w i => Z (w i) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 ^ ((slack B u : ℝ) - (Fintype.card ι * n : ℕ)) := ⟨_, rfl⟩
  have size : p * Fintype.card β = 2 ^ slack B u := by
    rw [hp, rpow_sub two_pos, rpow_natCast, rpow_natCast, range]
    push_cast
    exact div_mul_cancel₀ _ (by positivity)
  have flat : ((μ.iid ι).pr fun w => ¬p ≤ condMass (μ.iid ι) (fun w i => Z (w i)) w) ≤ 1 / 2 ^ (u + 2) := by
    refine le_trans (Law.pr_mono_support _ fun w hw lt => ?_) <| (Law.hoeffding_lower (fun _ : ι => μ) .univ
      (fun _ w => logb 2 (condMass μ Z w)) (fun _ _ => logb_condMass_bounds Z heavy) (Nat.cast_nonneg (slack B u))).trans
      (hoeffding_bound_le two copies)
    have le := (logb_le_iff_le_rpow one_lt_two (condMass_pos (fun w i => Z (w i)) hw)).2 (hp ▸ (not_le.1 lt).le)
    rw [logb_condMass_iid Z hw] at le
    simp only [ex_logb_condMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, copies] at le ⊢
    push_cast at le ⊢
    linarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) (slack B u))]
  have far := le_bias κ h (μ.iid ι) (fun w i => Z (w i)) (p := p) (by rw [hp]; positivity)
  obtain ⟨pos, small, eq⟩ := quarter_bounds u
  rw [size] at far
  rw [Law.pr_not] at flat
  nlinarith [inv_two_pow_slack_le two u]

/-- With at least `n + 1` bits of entropy left in each sample, the hash value is close to uniform. -/
theorem close_of_le_entropy (universal : (κ.map h).IsUniversalHash) (high : n + 1 ≤ μ.entropy - (μ.map Z).entropy) :
    (bias κ h (μ.iid ι) fun w i => Z (w i)) ≤ 1 / 2 ^ u := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 ^ (-(slack B u : ℝ) - (Fintype.card ι * n : ℕ)) := ⟨_, rfl⟩
  have size : p * Fintype.card β = 1 / 2 ^ slack B u := by
    rw [hp, rpow_sub two_pos, rpow_neg zero_le_two, rpow_natCast, rpow_natCast, range, one_div]
    push_cast
    exact div_mul_cancel₀ _ (by positivity)
  have flat : ((μ.iid ι).pr fun w => ¬condMass (μ.iid ι) (fun w i => Z (w i)) w ≤ p) ≤ 1 / 2 ^ (u + 2) := by
    refine le_trans (Law.pr_mono_support _ fun w hw lt => ?_) <| (Law.hoeffding_upper (fun _ : ι => μ) .univ
      (fun _ w => logb 2 (condMass μ Z w)) (fun _ _ => logb_condMass_bounds Z heavy) (Nat.cast_nonneg (slack B u))).trans
      (hoeffding_bound_le two copies)
    have le := (le_logb_iff_rpow_le one_lt_two (condMass_pos (fun w i => Z (w i)) hw)).2 (hp ▸ (not_le.1 lt).le)
    rw [logb_condMass_iid Z hw] at le
    simp only [ex_logb_condMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, copies] at le ⊢
    push_cast at le ⊢
    linarith [mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) (slack B u))]
  obtain ⟨pos, small, eq⟩ := quarter_bounds u
  rw [Law.pr_not] at flat
  have close := bias_le κ h (μ.iid ι) (fun w i => Z (w i)) (p := p) (δ := 1 / 2 ^ (u + 2)) universal
    (by rw [hp]; positivity) (by linarith) (by linarith)
  have root : √(Fintype.card β * (2 * p)) ≤ 2 * (1 / 2 ^ (u + 2)) :=
    sqrt_le_iff.2 ⟨by positivity, by nlinarith [inv_two_pow_slack_le two u]⟩
  linarith

end Cryptography.EntropyHashing
