import DepthThree.SizeOfForm

/-!
# Every fixed depth (Section 11)

Take the same function with larger groups, and let the switching lemma lower the depth to three. The groups shrink
under the restriction, but each keeps `ℓ` variables, which is enough for the correlation bound. The classical circuits
for parity give the matching upper bound.

The paper defines the number of groups by a search. Here it is `⌈(m log m)^(1/(D-1))⌉`, which has the same order.
-/

noncomputable section

namespace DepthThree

open Filter Finset Real

/-- **Step 3.** The groups survive. -/
theorem pr_group_dies {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} {Γ : Fin r → Finset ι} {p ℓ : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) (hℓ : 0 ≤ ℓ) (big : ∀ i, 2 * ℓ ≤ #(Γ i) * p) :
    ((randomSubset ι p).pr fun P => ∃ i, #(Γ i ∩ P) ≤ ℓ) ≤ r * exp (-(ℓ / 4)) := by
  refine (Law.pr_exists_le_card_mul_const _ (p := exp (-(ℓ / 4))) fun i => ?_).trans_eq (by rw [Fintype.card_fin])
  have := (subPoisson_binomial h0 h1 #(Γ i)).half (big i) (by positivity)
  rwa [← randomSubset_map_card_inter h0 h1, Law.pr_map, show 2 * ℓ / 2 = ℓ by ring,
    show 2 * ℓ / 8 = ℓ / 4 by ring] at this

/-- The lower bound at depth `d + 3`, before the parameters are chosen. -/
theorem size_deep_ge : ∀ᶠ r : ℕ in atTop, ∀ (d m k : ℕ) (ℓ : ℝ), 1 ≤ k → 500 * k ≤ r → 25 ≤ ℓ → k ≤ ℓ * logb 2 r / 50 →
    r * exp (-(ℓ / 4)) ≤ 1 / 2 → 20 * ℓ * (10 * k) ^ d ≤ m / r - 1 →
    2 ^ k ≤ 8 * (size (d + 3) (formOfParities m r) + m + 2) + 1 := by
  filter_upwards [exists_form_defeatsWide] with r ⟨a, good⟩ d m k ℓ pos hr hℓ hk survive big
  have one : (1 : ℝ) ≤ (10 * k) ^ d := one_le_pow₀ (by linarith [(Nat.one_le_cast.2 pos : (1 : ℝ) ≤ k)])
  have rare := pr_group_dies (Γ := group m r) (p := 1 / (10 * (10 * k) ^ d)) (ℓ := ℓ) (by positivity)
    ((div_le_one (by linarith)).2 (by linarith)) (by linarith)
    fun i => by rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith [(card_group m i).1]
  have bound := size_of_uncorrelated_after_restriction (f := fun x => formOfParities m r (Sum.elim a x)) pos
    (rare.trans survive) fun P alive x => by
      simp only [sign_formOfParities, parities_piecewise]
      exact (good _ _ _ ℓ k (fun i l ne => (group_disjoint m r ne).mono inter_subset_left inter_subset_left) hℓ
        (fun i => by linarith [not_le.1 (not_exists.1 alive i)]) hk).trans (two_rpow_le_one_div_pow hr)
  have := size_fix_le (D := d + 3) (by omega) (formOfParities m r) a
  rw [Fintype.card_fin] at bound
  omega

/-- With `r ≈ R = (m log m)^(1/(d+2))` groups and `k` a small multiple of `R`, the groups are long enough. This is where
the logarithm is gained. -/
private theorem groups_long {d : ℕ} {m r R k : ℝ} (hR : R ^ (d + 2) = m * logb 2 m) (one : 1 < R) (lower : R ≤ r)
    (upper : r ≤ 2 * R) (hm : 2 * r ≤ m) (k0 : 0 ≤ k) (hk : k ≤ 1 / (4000 * (d + 2)) * R) :
    20 * (50 * k / logb 2 r) * (10 * k) ^ d ≤ m / r - 1 := by
  have R0 : 0 < R := by linarith
  have r0 : 0 < r := by linarith
  have m0 : 0 < m := by linarith
  have logr : 0 < logb 2 r := logb_pos one_lt_two (by linarith)
  have logm : 1 ≤ logb 2 m := one_le_logb one_lt_two (by linarith)
  have logs : logb 2 m / (d + 2) ≤ logb 2 r := by
    have := logb_two_le_logb_two m0
      ((le_mul_of_one_le_right m0.le logm).trans (hR.ge.trans (pow_le_pow_left₀ R0.le lower _)))
    rw [logb_pow] at this
    exact (div_le_iff₀' (by positivity)).2 (by exact_mod_cast this)
  have length : m / (2 * R) / 2 ≤ m / r - 1 := by
    linarith [div_le_div_of_nonneg_left m0.le r0 upper, (le_div_iff₀ r0).2 hm]
  have small : 10 * k ≤ R := by
    have : 1 / (4000 * (d + 2) : ℝ) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [d.cast_nonneg (α := ℝ)])
    linarith [mul_le_mul_of_nonneg_right this R0.le]
  rw [show 20 * (50 * k / logb 2 r) * (10 * k) ^ d = 1000 * (k * (10 * k) ^ d) / logb 2 r by ring, div_le_iff₀ logr]
  calc _ ≤ 1000 * (1 / (4000 * (d + 2)) * R * R ^ d) := by gcongr
    _ = m / (2 * R) / 2 * (logb 2 m / (d + 2)) := by
        rw [div_div, div_mul_div_comm m, ← hR]
        field_simp
        ring
    _ ≤ _ := mul_le_mul length logs (by positivity) (le_trans (by positivity) length)

private theorem eventually_survive {α c : ℝ} (α0 : 0 < α) (c0 : 0 < c) : ∀ᶠ m : ℕ in atTop,
    let r := ⌈(m * logb 2 m) ^ α⌉₊
    let ℓ := 50 * ⌊c * (m * logb 2 m) ^ α⌋₊ / logb 2 r
    25 ≤ ℓ ∧ r * exp (-(ℓ / 4)) ≤ 1 / 2 := by
  dsimp only
  growth

/-- The number of groups at depth `d + 3`. -/
def deepGroupCount (d m : ℕ) : ℕ := ⌈(m * logb 2 m) ^ ((d + 2 : ℕ) : ℝ)⁻¹⌉₊

theorem inv_le_half (d : ℕ) : ((d + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le two_pos (by simp)

theorem few_coefficients (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, deepGroupCount d m * blockSize (deepGroupCount d m) ≤ (m : ℝ) ^ (0.99 : ℝ) := by
  have α0 : 0 < ((d + 2 : ℕ) : ℝ)⁻¹ := by positivity
  have α1 := inv_le_half d
  unfold deepGroupCount
  generalize ((d + 2 : ℕ) : ℝ)⁻¹ = α at *
  growth

/-- **The lower bound of Theorem 1.2, before padding.** -/
theorem eventually_size_deep_ge (d : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    (2 : ℝ) ^ (c * (m * logb 2 m) ^ ((d + 2 : ℕ) : ℝ)⁻¹) ≤ size (d + 3) (formOfParities m (deepGroupCount d m)) := by
  have root (m : ℕ) := rpow_inv_natCast_pow (by positivity : 0 ≤ m * logb 2 m) (by omega : d + 2 ≠ 0)
  have long := @groups_long d
  have α0 : 0 < ((d + 2 : ℕ) : ℝ)⁻¹ := by positivity
  have α1 := inv_le_half d
  have c0 : 0 < 1 / (4000 * (d + 2) : ℝ) := by positivity
  have c1 : 1 / (4000 * (d + 2) : ℝ) ≤ 1 / 500 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [d.cast_nonneg (α := ℝ)])
  unfold deepGroupCount
  generalize ((d + 2 : ℕ) : ℝ)⁻¹ = α at *
  generalize 1 / (4000 * (d + 2) : ℝ) = c at *
  let R (m : ℕ) := (m * logb 2 m) ^ α
  let r (m : ℕ) := ⌈R m⌉₊
  let k (m : ℕ) := ⌊c * R m⌋₊
  let ℓ (m : ℕ) := 50 * k m / logb 2 (r m)
  have large : ∀ᶠ m : ℕ in atTop, 1 < R m ∧ (2 * r m : ℝ) ≤ m ∧ 10 ≤ c * R m ∧ m + 3 ≤ (2 : ℝ) ^ (c * R m / 2) := by
    clear root long
    growth
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [(by clear root long large; growth : Tendsto (fun m => r m) atTop atTop).eventually size_deep_ge,
    large, eventually_survive α0 c0] with m bound ⟨one, hm, ten, inputs⟩ ⟨hℓ, survive⟩
  have lower : R m ≤ r m := Nat.le_ceil _
  have upper : r m < R m + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk : k m ≤ c * R m := Nat.floor_le (mul_nonneg c0.le (by linarith))
  have logr : 0 < logb 2 (r m) := logb_pos one_lt_two (by linarith)
  have hr : (500 * k m : ℝ) ≤ r m := by linarith [mul_le_mul_of_nonneg_right c1 (by linarith : 0 ≤ R m)]
  have wires := bound d m (k m) (ℓ m) (Nat.floor_pos.2 (by linarith)) (by exact_mod_cast hr) hℓ
    (by rw [div_mul_cancel₀ _ logr.ne']; linarith) survive
    (long (root m) one lower (by linarith) hm (Nat.cast_nonneg _) hk)
  rw [div_mul_eq_mul_div]
  exact two_rpow_le_of_wires wires ten inputs

/-- **The matching upper bound.** Guess the parities, and check each of them with the classical circuit. -/
theorem eventually_size_deep_le (d : ℕ) : ∀ᶠ m : ℕ in atTop, size (d + 3) (formOfParities m (deepGroupCount d m)) ≤
    (2 : ℝ) ^ ((4 * d + 8) * (m * logb 2 m) ^ ((d + 2 : ℕ) : ℝ)⁻¹) := by
  have root (m : ℕ) := rpow_inv_natCast_pow (by positivity : 0 ≤ m * logb 2 m) (by omega : d + 2 ≠ 0)
  have α0 : 0 < ((d + 2 : ℕ) : ℝ)⁻¹ := by positivity
  unfold deepGroupCount
  generalize ((d + 2 : ℕ) : ℝ)⁻¹ = α at *
  have large : ∀ᶠ m : ℕ in atTop, 4 ≤ (m * logb 2 m) ^ α ∧ 2 ≤ logb 2 m := by
    clear root
    growth
  filter_upwards [large] with m ⟨four, log⟩
  have lower := Nat.le_ceil ((m * logb 2 m) ^ α)
  have upper := Nat.ceil_lt_add_one (by linarith : 0 ≤ (m * logb 2 m) ^ α)
  have power : m * logb 2 m ≤ (⌈(m * logb 2 m) ^ α⌉₊ : ℝ) ^ (d + 2) :=
    (root m).ge.trans (pow_le_pow_left₀ (by linarith) lower _)
  generalize ⌈(m * logb 2 m) ^ α⌉₊ = r at *
  have r4 : (4 : ℝ) ≤ r := four.trans lower
  have block : blockSize r ≤ r :=
    Nat.ceil_le.2 ((rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (rpow_one _))
  have groups : (m / r + 1 : ℝ) ≤ r ^ (d + 1) := by
    have two : (r : ℝ) ≤ r ^ (d + 1) := le_self_pow₀ (by linarith) d.succ_ne_zero
    have : (m / r : ℝ) ≤ r ^ (d + 1) / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos, ← pow_succ]
      linarith [mul_le_mul_of_nonneg_left log m.cast_nonneg]
    linarith
  have checks : r + r + 2 ≤ 2 ^ r := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (by exact_mod_cast r4 : 4 ≤ r)
    have : t < 2 ^ t := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  refine (Nat.cast_le.2 (size_formOfParities_le (Nat.mul_le_mul_left r block) le_rfl groups checks)).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast]
  refine rpow_le_rpow_of_exponent_le one_le_two ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_left (by linarith : (r : ℝ) ≤ 2 * (m * logb 2 m) ^ α)
    (by positivity : (0 : ℝ) ≤ 2 * d + 4)]

end DepthThree
