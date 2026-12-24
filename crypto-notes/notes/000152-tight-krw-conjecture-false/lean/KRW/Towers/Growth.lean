import KRW.Towers.Basic
import KRW.Formulas.Counting

/-!
# Two ways to build a deep tower

Either one adds a layer at a time, or one keeps composing the tower with itself. The second way is proved once, in a form that
serves both (Self-composition) and the conjecture with a polylogarithmic loss.
-/

noncomputable section

namespace KRW

open Filter Real

variable {M : Measure} {k h : ℕ} {d d' : ℝ}

/-- Some tower of `h` functions on `k` bits has measure at least `d`. -/
def HasTower (M : Measure) (k h : ℕ) (d : ℝ) : Prop := ∃ (n : ℕ) (f : BoolFn (Fin n)), IsTower k h f ∧ d ≤ M.of f

theorem HasTower.mono (tower : HasTower M k h d) (le : d' ≤ d) : HasTower M k h d' :=
  let ⟨n, f, hf, deep⟩ := tower; ⟨n, f, hf, le.trans deep⟩

/-- Towers of at most `k` functions on `k` bits reach the measure `Ω(kᵉ)`. -/
def DeepTowers (M : Measure) (e : ℝ) : Prop := ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∃ h ≤ k, HasTower M k h (c * (k : ℝ) ^ e)

/-! ## A layer at a time -/

/-- If one more layer, on top or underneath, can add `εk` as long as there are at most `2^(δk)` input bits, then `√k` layers reach
`ε k^(3/2)`. -/
theorem deepTowers_of_layers {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (layer : ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (f : BoolFn (Fin n)), f.NonConstant → lg (n * k) ≤ δ * k →
      ∃ g : BoolFn (Fin k), M.of f + ε * k ≤ M.of (g ⋄ f) ∨ M.of f + ε * k ≤ M.of (f ⋄ g)) : DeepTowers M (3 / 2) := by
  refine ⟨ε, hε, ?_⟩
  filter_upwards [layer, eventually_negligible (θ := 1 / 2) (by norm_num) (by norm_num) hδ 1] with k layer ⟨two, _, short⟩
  have one : (1 : ℝ) ≤ k := by exact_mod_cast one_le_two.trans two
  have pos : (0 : ℝ) < k := by linarith
  have build (j : ℕ) (hj : j ≤ ⌈(k : ℝ) ^ (1 / 2 : ℝ)⌉₊) :
      ∃ (n : ℕ) (f : BoolFn (Fin n)), IsTower k j f ∧ f.NonConstant ∧ ε * k * j ≤ M.of f := by
    induction j with
    | zero => exact ⟨1, _, .id, ⟨fun _ => true, fun _ => false, by simp⟩, by simpa using M.of_nonneg _⟩
    | succ j ih =>
      obtain ⟨n, f, tower, nonconst, deep⟩ := ih (by omega)
      have few : lg (n * k) ≤ δ * k := by
        rw [tower.arity, ← pow_succ, lg_pow]
        linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hj) (lg_nonneg k)]
      obtain ⟨n', f', tower', deep'⟩ : HasTower M k (j + 1) (ε * k * (j + 1 : ℕ)) := by
        obtain ⟨g, top | under⟩ := layer n f nonconst few
        · exact ⟨_, stack g f, Nat.add_comm 1 j ▸ (IsTower.layer g).stack tower, by rw [of_stack]; push_cast; linarith⟩
        · exact ⟨_, stack f g, tower.stack (.layer g), by rw [of_stack]; push_cast; linarith⟩
      exact ⟨n', f', tower', M.nonConstant_of_pos (lt_of_lt_of_le (by positivity) deep'), deep'⟩
  obtain ⟨n, f, tower, -, deep⟩ := build _ le_rfl
  refine ⟨_, Nat.ceil_le.2 (rpow_le_self_of_one_le one (by norm_num)), n, f, tower, le_trans ?_ deep⟩
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add pos, rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

/-! ## Doubling -/

/-- Composing a function with itself multiplies its measure by `β`, up to a loss of `O(logᵃ n)`. -/
def Doubling (M : Measure) (β a : ℝ) : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (f : BoolFn (Fin n)), f.NonConstant → β * M.of f - c * lg n ^ a ≤ M.of (f ⋄ f)

variable {β a γ s δ : ℝ}

/-- Up to the height `h = k^δ`, the loss is small against `h^γ k`. -/
theorem eventually_loss_le {ε : ℝ} (hs : 0 ≤ s) (ha : a ≤ γ + s) (hδ : δ * s < 1) (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h ≤ (k : ℝ) ^ δ → c * lg (k ^ h) ^ a ≤ (h : ℝ) ^ γ * (ε * k) := by
  filter_upwards [eventually_ge_atTop 2, eventually_rpow_mul_lg_le hδ hε |c| ⌈a⌉₊] with k two small h one low
  have one : (1 : ℝ) ≤ h := by exact_mod_cast one
  have pos : (0 : ℝ) < h := by linarith
  have height : (h : ℝ) ^ a ≤ (h : ℝ) ^ γ * (k : ℝ) ^ (δ * s) := by
    refine (rpow_le_rpow_of_exponent_le one ha).trans ?_
    rw [rpow_add pos, rpow_mul k.cast_nonneg]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow pos.le low hs) (by positivity)
  have width : lg k ^ a ≤ lg k ^ ⌈a⌉₊ := by
    simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_le (one_le_lg two) (Nat.le_ceil a)
  rw [rpow_one] at small
  calc c * lg (k ^ h) ^ a ≤ |c| * lg (k ^ h) ^ a := mul_le_mul_of_nonneg_right (le_abs_self c) (rpow_nonneg (lg_nonneg _) a)
    _ ≤ |c| * ((h : ℝ) ^ γ * (k : ℝ) ^ (δ * s) * lg k ^ ⌈a⌉₊) := by
      rw [lg_pow, mul_rpow pos.le (lg_nonneg k)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul height width (rpow_nonneg (lg_nonneg k) a) (by positivity)) (abs_nonneg c)
    _ = (h : ℝ) ^ γ * (|c| * ((k : ℝ) ^ (δ * s) * lg k ^ ⌈a⌉₊)) := by ring
    _ ≤ (h : ℝ) ^ γ * (ε * k) := mul_le_mul_of_nonneg_left small (by positivity)

/-- Start from a hard function on `k` bits. While the loss is small, each doubling multiplies the measure by `2^γ < β`. -/
theorem Doubling.hasTower (hyp : Doubling M β a) (hγ : 2 ^ γ < β) (hs : 0 ≤ s) (ha : a ≤ γ + s) (hδ : δ * s < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, (2 ^ j : ℕ) ≤ (k : ℝ) ^ δ → HasTower M k (2 ^ j) (((2 ^ j : ℕ) : ℝ) ^ γ * (k / 2)) := by
  obtain ⟨c, hyp⟩ := hyp
  have hβ : 0 < β := lt_trans (by positivity) hγ
  filter_upwards [exists_le_of M one_half_pos, eventually_loss_le hs ha hδ (half_pos (sub_pos.2 hγ)) c, eventually_gt_atTop 0]
    with k ⟨f₀, hard⟩ loss pos j low
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 pos
  induction j with
  | zero => exact ⟨k, f₀, .layer f₀, by rw [pow_zero, Nat.cast_one, one_rpow]; linarith⟩
  | succ j ih =>
    have low : (2 ^ j : ℕ) ≤ (k : ℝ) ^ δ := (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos j.le_succ)).trans low
    obtain ⟨n, f, tower, deep⟩ := ih low
    have doubled := hyp n f (M.nonConstant_of_pos (lt_of_lt_of_le (by positivity) deep))
    have loss := loss (2 ^ j) Nat.one_le_two_pow low
    rw [← tower.arity] at loss
    refine ⟨_, stack f f, (show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by omega) ▸ tower.stack tower, ?_⟩
    rw [of_stack, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_rpow (Nat.cast_nonneg _) zero_le_two]
    linarith [mul_le_mul_of_nonneg_left deep hβ.le]

theorem Doubling.deepTowers (hyp : Doubling M β a) (γ0 : 0 ≤ γ) (hγ : 2 ^ γ < β) (hs : 0 ≤ s) (ha : a ≤ γ + s) (δ0 : 0 ≤ δ)
    (δ1 : δ ≤ 1) (hδ : δ * s < 1) : DeepTowers M (δ * γ + 1) := by
  refine ⟨1 / 2 ^ γ / 2, by positivity, ?_⟩
  filter_upwards [hyp.hasTower hγ hs ha hδ, eventually_ge_atTop 1] with k towers one
  have one : (1 : ℝ) ≤ k := by exact_mod_cast one
  have pos : (0 : ℝ) < k := by linarith
  obtain ⟨j, low, high⟩ := exists_nat_pow_near (one_le_rpow one δ0) one_lt_two
  have low : (2 ^ j : ℕ) ≤ (k : ℝ) ^ δ := by exact_mod_cast low
  refine ⟨2 ^ j, Nat.cast_le.1 (low.trans (rpow_le_self_of_one_le one δ1)), (towers j low).mono ?_⟩
  calc 1 / 2 ^ γ / 2 * (k : ℝ) ^ (δ * γ + 1) = ((k : ℝ) ^ δ / 2) ^ γ * (k / 2) := by
        rw [rpow_add pos, rpow_one, rpow_mul pos.le, div_rpow (by positivity) zero_le_two]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (rpow_le_rpow (by positivity) (by rw [pow_succ] at high; push_cast; linarith) γ0) (by positivity)

theorem exists_two_rpow_lt (hβ : 1 < β) : ∃ γ > (0 : ℝ), (2 : ℝ) ^ γ < β :=
  (exists_between (logb_pos one_lt_two hβ)).imp fun _ h => ⟨h.1, (lt_logb_iff_rpow_lt one_lt_two (by linarith)).1 h.2⟩

/-- A constant number of doublings passes any multiple of `k`. -/
theorem Doubling.exists_tower (hyp : Doubling M β a) (hβ : 1 < β) (K : ℝ) :
    ∃ h : ℕ, 1 ≤ h ∧ ∀ᶠ k : ℕ in atTop, HasTower M k h (K * k) := by
  obtain ⟨γ, γ0, hγ⟩ := exists_two_rpow_lt hβ
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * K) (one_lt_rpow one_lt_two γ0)
  rw [← rpow_natCast, ← rpow_mul zero_le_two, mul_comm γ, rpow_mul zero_le_two, rpow_natCast] at hj
  have δ0 : 0 < 1 / (|a| + 1) := by positivity
  have hδ : 1 / (|a| + 1) * |a| < 1 := by rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
  refine ⟨2 ^ j, Nat.one_le_two_pow, ?_⟩
  filter_upwards [hyp.hasTower hγ (abs_nonneg a) (by linarith [le_abs_self a]) hδ,
    ((tendsto_rpow_atTop δ0).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((2 ^ j : ℕ) : ℝ)] with k towers low
  exact (towers j low).mono (by push_cast; linarith [mul_le_mul_of_nonneg_right hj.le k.cast_nonneg])

end KRW
