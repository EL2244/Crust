import EarlyWarning.Tests.Shearer
import Shared.Probability.Concentration.Jensen

/-!
# The averaging step

The proofs of Theorems 6.2 and 6.5 pass three times from a bound for each `x` to a bound on average: over `ρ` in both, and over
the next errors in Step 1 of Theorem 6.5. It is the same use of Jensen's inequality each time, and it is proved here once.
-/

noncomputable section
namespace EarlyWarning.Tests
open Real

/-- On `[0, ∞)` the function `Γ` is non-increasing, while `Ψ(h) = 2 ^ (h R) Γ(h)` is non-decreasing and convex. -/
structure DecaysGently (R : ℝ) (Γ : ℝ → ℝ) : Prop where
  antitone : AntitoneOn Γ (Set.Ici 0)
  monotone : MonotoneOn (fun h => 2 ^ (h * R) * Γ h) (Set.Ici 0)
  convex : ConvexOn ℝ (Set.Ici 0) fun h => 2 ^ (h * R) * Γ h

variable {α : Type} {R : ℝ} {Γ : ℝ → ℝ}

theorem decaysGently_rpow {v : ℝ} (nonneg : 0 ≤ v) (le : v ≤ R) : DecaysGently R fun h => 2 ^ (-h * v) := by
  have Ψ (h : ℝ) : (2 : ℝ) ^ (h * R) * 2 ^ (-h * v) = 2 ^ ((R - v) * h + 0) := by
    rw [← rpow_add two_pos]
    congr 1
    ring
  refine ⟨fun x _ y _ h => ?_, fun x _ y _ h => ?_, ?_⟩
  · exact rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (neg_le_neg h) nonneg)
  · simp only [Ψ, add_zero]
    exact rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left h (sub_nonneg.2 le))
  · simp only [Ψ]
    exact (convexOn_rpow_left two_pos).comp_mul_add (convex_Ici 0) _ _ fun _ _ => trivial

/-- The bound `2 ^ (-a) Γ((s - a) / R)` in terms of `Ψ`. -/
theorem rpow_mul_eq (hR : 0 < R) (s a y : ℝ) : 2 ^ (-a) * y = 2 ^ (-s) * (2 ^ ((s - a) / R * R) * y) := by
  rw [div_mul_cancel₀ _ hR.ne', ← mul_assoc, ← rpow_add two_pos]
  congr 2
  ring

namespace DecaysGently

/-- The bound `2 ^ (-a) Γ((s - a) / R)` is non-increasing in `s` and in `a`. -/
theorem bound_le (hΓ : DecaysGently R Γ) (hR : 0 < R) {s a s' a' : ℝ} (hs : s' ≤ s) (ha : a' ≤ a) (le : a ≤ s) (le' : a' ≤ s') :
    2 ^ (-a) * Γ ((s - a) / R) ≤ 2 ^ (-a') * Γ ((s' - a') / R) := by
  have mem {s a : ℝ} (h : a ≤ s) : (s - a) / R ∈ Set.Ici 0 := div_nonneg (sub_nonneg.2 h) hR.le
  calc _ ≤ 2 ^ (-a') * Γ ((s - a') / R) := by
        rw [rpow_mul_eq hR s a, rpow_mul_eq hR s a']
        exact mul_le_mul_of_nonneg_left (hΓ.monotone (mem le) (mem (ha.trans le)) (by gcongr)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hΓ.antitone (mem le') (mem (ha.trans le)) (by gcongr)) (by positivity)

/-- Let `G x ≥ Γ(σ / R)` wherever the probability `w x = 2 ^ (-σ)` is positive. If `w` has mean at least `2 ^ (-s)` and varies by
at most `a` bits, then the worst case for the mean of `G` is that `w` is constant on a set of probability `2 ^ (-a)`, and zero
elsewhere. -/
theorem le_ex (hΓ : DecaysGently R Γ) (hR : 0 < R) {μ : Law α} {w G : α → ℝ} {s a : ℝ} (w0 : ∀ x, 0 ≤ w x) (w1 : ∀ x, w x ≤ 1)
    (G0 : ∀ x, 0 ≤ G x) (hG : ∀ x ∈ μ.support, 0 < w x → Γ (-logb 2 (w x) / R) ≤ G x) (mean : 2 ^ (-s) ≤ μ.ex w)
    (varies : divergence μ w ≤ a) (le : a ≤ s) : 2 ^ (-a) * Γ ((s - a) / R) ≤ μ.ex G := by
  have pos : 0 < μ.ex w := lt_of_lt_of_le (by positivity) mean
  have nonneg (x : α) : 0 ≤ -logb 2 (w x) := neg_nonneg.2 (logb_nonpos one_lt_two (w0 x) (w1 x))
  have mean_σ : ((weighted μ w0 pos).ex fun x => -logb 2 (w x)) = -logb 2 (μ.ex w) - divergence μ w := by
    rw [Law.ex_neg, ex_weighted_logb, neg_add']
  have jensen := hΓ.convex.map_ex_le (X := fun x => -logb 2 (w x) / R) (weighted μ w0 pos) fun x _ => div_nonneg (nonneg x) hR.le
  rw [Law.ex_div_const, mean_σ, ex_weighted, le_div_iff₀' pos] at jensen
  refine (hΓ.bound_le hR (neg_le.1 ((le_logb_iff_rpow_le one_lt_two pos).2 mean)) varies le
    (sub_nonneg.1 (mean_σ ▸ Law.ex_nonneg _ _ nonneg))).trans ?_
  rw [rpow_mul_eq hR (-logb 2 (μ.ex w)), neg_neg, two_rpow_logb pos]
  refine jensen.trans (μ.ex_mono_support fun x hx => ?_)
  rcases (w0 x).eq_or_lt with zero | hw
  · simpa [← zero] using G0 x
  · rw [div_mul_cancel₀ _ hR.ne', rpow_neg zero_le_two, two_rpow_logb hw, mul_inv_cancel_left₀ hw.ne']
    exact hG x hx hw

/-- Averaging over the next `b` errors. By Shearer's inequality they cost at most `rate S (b + m)` bits each. -/
theorem le_ex_next_errors {Ω : Type} [Finite Ω] [Nonempty Ω] {S : Set (List Ω)} {b m : ℕ} (hΓ : DecaysGently m Γ) (hm : 0 < m)
    (hS : Reorderable S) (pos : 0 < density S (b + m)) {G : List Ω → ℝ} (G0 : ∀ z, 0 ≤ G z)
    (hG : ∀ z, z.length = b → 0 < density (completions S z) m → Γ (rate (completions S z) m) ≤ G z) :
    2 ^ (-rate S (b + m) * b) * Γ (rate S (b + m)) ≤ (randomList Ω b).ex G := by
  have long : 0 < b + m := by omega
  have nonneg : 0 ≤ rate S (b + m) :=
    div_nonneg (neg_nonneg.2 (logb_nonpos one_lt_two pos.le (density_le_one _ _))) (Nat.cast_nonneg _)
  have := hΓ.le_ex (s := rate S (b + m) * (b + m : ℕ)) (Nat.cast_pos.2 hm) (fun _ => density_nonneg _ _)
    (fun _ => density_le_one _ _) G0 (fun z hz => hG z (mem_support_randomList.1 hz))
    (by rw [rate, div_mul_cancel₀ _ (Nat.cast_pos.2 long).ne', neg_neg, two_rpow_logb pos, density_add])
    (shearer hS long pos) (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_add_right b m)) nonneg)
  rwa [← mul_sub, Nat.cast_add, add_sub_cancel_left, mul_div_cancel_right₀ _ (Nat.cast_pos.2 hm).ne', ← neg_mul] at this

end DecaysGently
end EarlyWarning.Tests
