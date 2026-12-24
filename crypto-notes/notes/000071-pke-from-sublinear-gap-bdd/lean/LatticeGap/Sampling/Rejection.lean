import LatticeGap.Sampling.Basic
import Shared.Probability.Sampling
/-! # Biased coins and rejection sampling -/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Real

variable {α : Type} {e : α → Tree} {Y : α → Type} [∀ a, Coded (Y a)] {x : α → ℚ} {T : α → ℕ}

/-! ## Coins -/

private theorem coin_div {k d : ℕ} [NeZero d] (h : k ≤ d) :
    coin (k / d) = law fun u : ZMod d => decide (u.val < k) := by
  have count : (Finset.univ.filter fun u : ZMod d => decide (u.val < k) = true).card = (Finset.range k).card := by
    refine Finset.card_bij (fun u _ => u.val) (by simp) (fun _ _ _ _ h => ZMod.val_injective d h) fun i hi => ?_
    have lt := Finset.mem_range.1 hi
    exact ⟨i, by simpa only [Finset.mem_filter, ZMod.val_cast_of_lt (lt.trans_le h), Finset.mem_univ, true_and,
      decide_eq_true_eq] using lt, ZMod.val_cast_of_lt (lt.trans_le h)⟩
  rw [law, Law.map_eq_coin, pr_unif, count, Finset.card_range, ZMod.card]

theorem papprox_coin_rat (hx : BTime e x) : PApprox e fun a => coin (x a) := by
  obtain ⟨p, hp, eq⟩ : ∃ p : α → ℚ, BTime e p ∧ ∀ a, p a = max 0 (min 1 (x a)) :=
    ⟨fun a => max 0 (min 1 (x a)), by polytime, fun _ => rfl⟩
  have (a : α) : NeZero (p a).den := ⟨(p a).den_nz⟩
  refine ((papprox_unif_zmod hp.ratDen).map (f := fun a u => decide (u.val.val < (p a).num.toNat))
    (by polytime)).congr fun a => ?_
  have fraction : ((p a).num.toNat / (p a).den : ℝ) = max 0 (min 1 (x a : ℝ)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 (eq a ▸ le_max_left _ _)), ← Rat.cast_def, eq]
    push_cast
    rfl
  have le := fraction.trans_le (max_le zero_le_one (min_le_left _ _))
  rw [coin_eq_clamp, ← fraction]
  exact coin_div (Nat.cast_le.1 ((div_le_one (Nat.cast_pos.2 (p a).den_pos)).1 le))

private theorem close_coin {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (p' : ℝ) : Close |p - p'| (coin p') (coin p) := by
  rw [coin_eq_clamp p', ← statDist_le_iff,
    statDist_coin (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)) h0 h1, abs_le]
  have := le_abs_self (p - p')
  have := neg_le_abs (p - p')
  rw [max_def, min_def]
  split_ifs <;> constructor <;> linarith

/-- For a small `x`, the Taylor series of `exp (-x)` converges fast. -/
private theorem papprox_coin_exp_small (hx : BTime e x) (range : ∀ a, 0 ≤ (x a : ℝ) ∧ (x a : ℝ) ≤ 1 / 2) :
    PApprox e fun a => coin (exp (-x a)) := by
  refine papprox_of_limit (fun a κ => coin (∑ i ∈ Finset.range (κ + 1), (-x a) ^ i / i.factorial : ℚ)) 1
    (papprox_coin_rat (by polytime)) fun a κ => ?_
  obtain ⟨low, high⟩ := range a
  have small : |-(x a : ℝ)| ≤ 1 / 2 := by rwa [abs_neg, abs_of_nonneg low]
  have factor : ((κ + 1).succ : ℝ) / ((κ + 1).factorial * (κ + 1 : ℕ)) ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have := Nat.mul_le_mul_right (κ + 1) (Nat.factorial_pos (κ + 1))
    exact_mod_cast (by omega : (κ + 1).succ ≤ 2 * ((κ + 1).factorial * (κ + 1)))
  refine (close_coin (exp_pos _).le (exp_le_one_iff.2 (by linarith)) _).mono ?_
  push_cast
  refine (exp_bound (small.trans (by norm_num)) κ.succ_pos).trans
    ((mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) small _) factor (by positivity) (by positivity)).trans_eq ?_)
  rw [pow_succ, one_div_pow]
  ring

/-- A coin with the bias `exp (-x)` is the conjunction of `k` coins with the bias `exp (-x / k)`. -/
theorem papprox_coin_exp (hx : BTime e x) (hT : PTime e T) (range : ∀ a, 0 ≤ x a ∧ x a ≤ T a) :
    PApprox e fun a => coin (exp (-x a)) := by
  obtain ⟨k, hk, large⟩ : ∃ k : α → ℕ, PTime e k ∧ ∀ a, 2 * T a < k a :=
    ⟨fun a => 2 * T a + 1, by polytime, fun _ => Nat.lt_succ_self _⟩
  have pos (a : α) : (0 : ℝ) < k a := Nat.cast_pos.2 (Nat.zero_lt_of_lt (large a))
  have small (a : α) : 0 ≤ ((x a / k a : ℚ) : ℝ) ∧ ((x a / k a : ℚ) : ℝ) ≤ 1 / 2 := by
    have : 0 ≤ (x a : ℝ) ∧ (x a : ℝ) ≤ T a ∧ (2 * T a : ℝ) < k a :=
      ⟨by exact_mod_cast (range a).1, by exact_mod_cast (range a).2, by exact_mod_cast large a⟩
    push_cast
    exact ⟨div_nonneg this.1 (pos a).le, (div_le_iff₀ (pos a)).2 (by linarith [this.2.1, this.2.2])⟩
  refine (((papprox_coin_exp_small (by polytime) small).iid (.fin hk)).map
    (f := fun _ b => decide (∀ i, b i = true)) (by polytime)).congr fun a => ?_
  rw [Law.map_eq_coin]
  simp only [decide_eq_true_eq]
  rw [Law.pr_pi_forall _ fun _ b => b = true, pr_coin (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 (small a).1)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul]
  push_cast
  rw [mul_neg, mul_div_cancel₀ _ (pos a).ne']

/-! ## Rejection -/

private theorem all_fail_le {p : ℝ} {T : ℕ} (le : p ≤ 1) (often : 1 ≤ T * p) (κ : ℕ) : (1 - p) ^ (κ * T) ≤ 1 / 2 ^ κ :=
  have enough := mul_le_mul_of_nonneg_left often (Nat.cast_nonneg κ)
  calc (1 - p) ^ (κ * T) ≤ exp (-p) ^ (κ * T) := pow_le_pow_left₀ (sub_nonneg.2 le) (one_sub_le_exp_neg p) _
    _ ≤ exp (-κ) := by rw [← exp_nat_mul, exp_le_exp]; push_cast; linarith
    _ ≤ 1 / 2 ^ κ := exp_neg_le_half_pow κ

/-- Repeat an experiment until it succeeds. -/
private theorem papprox_until {μ : ∀ a, Law (Y a × Bool)} (hμ : PApprox e μ) (hT : PTime e T)
    (often : ∀ a, 1 ≤ T a * (μ a).pr (·.2 = true)) : PApprox e fun a => (μ a).cond (·.2 = true) := by
  obtain ⟨ρ, hρ, -⟩ := hμ.exists_sample (k := fun _ => 0) (.const 0)
  obtain ⟨junk, hjunk, -⟩ := hρ.exists_ptime
  refine papprox_of_limit (fun a κ => ((μ a).iid (Fin (κ * T a))).map fun tries =>
    ((List.ofFn tries).find? fun y => decide (y.2 = true)).getD (junk a)) 1 (by polytime) fun a κ => ?_
  rw [Nat.cast_one]
  exact ((μ a).close_iid_find? (·.2 = true) (κ * T a) (junk a)).mono (all_fail_le (Law.pr_le_one _ _) (often a) κ)

/-- **Rejection sampling.** Draw `y` from `μ` and keep it with probability `f y`. If this succeeds once in `T` tries, it
samples the law `ν` whose density with respect to `μ` is proportional to `f`. -/
theorem papprox_by_rejection {μ ν : ∀ a, Law (Y a)} (f : ∀ a, Y a → ℝ) (hμ : PApprox e μ)
    (hf : PApprox (ext e Y) fun p => coin (f p.1 p.2)) (hT : PTime e T) (range : ∀ a y, 0 ≤ f a y ∧ f a y ≤ 1)
    (c : α → ℝ) (density : ∀ a φ, ((μ a).ex fun y => f a y * φ y) = c a * (ν a).ex φ) (often : ∀ a, 1 ≤ T a * c a) :
    PApprox e ν := by
  let trial (a : α) := (μ a).bind fun y => (coin (f a y)).map fun keep => (y, keep)
  have htrial : PApprox e trial := hμ.bind (hf.map (f := fun p keep => (p.2, keep)) (by polytime))
  have kept (a : α) (φ : Y a → ℝ) : ((trial a).ex fun p => if p.2 = true then φ p.1 else 0) = c a * (ν a).ex φ := by
    rw [← density]
    exact (μ a).ex_congr fun y => by simp [ex_coin (range a y).1 (range a y).2]
  have success (a : α) : (trial a).pr (·.2 = true) = c a := by rw [Law.pr_eq, kept a fun _ => 1, Law.ex_const, mul_one]
  refine ((papprox_until htrial hT fun a => success a ▸ often a).map (f := fun _ p => p.1) (by polytime)).congr
    fun a => Law.ext' fun φ => mul_left_cancel₀ (a := c a) (right_ne_zero_of_mul (one_pos.trans_le (often a)).ne') ?_
  rw [← kept, ← success, Law.ex_map, Law.pr_mul_ex_cond]

end LatticeGap
