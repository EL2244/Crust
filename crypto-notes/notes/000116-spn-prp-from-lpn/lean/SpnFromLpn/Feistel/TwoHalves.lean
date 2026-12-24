import SpnFromLpn.Feistel.Images
import Shared.Cryptography.Ideal.Permutations
import Shared.Cryptography.Ideal.Transcripts

/-!
# Two weak halves make a strong permutation

Suppose that the first half of a cipher sends any fixed distinct plaintexts to nearly uniform values, and that the second
half, run backward, does the same for ciphertexts. The two then meet in the middle almost as often as uniform values would.
So no transcript is much less likely than for a uniform permutation, and adaptive queries in both directions do not help.
-/

noncomputable section
namespace SpnFromLpn.Feistel
open Cryptography Equiv Fintype

variable {X Z ι : Type} {δ : ℝ}

/-- Independent samples from two nearly uniform laws are equal almost as often as uniform ones. -/
theorem le_pr_meet [Fintype Z] [Nonempty Z] {μ ν : Law Z} (hμ : Close δ μ (unif Z)) (hν : Close δ ν (unif Z)) :
    (1 - 2 * δ) * (1 / card Z) ≤ ν.ex μ.mass := by
  classical
  generalize hu : (1 / card Z : ℝ) = u
  have u0 : 0 ≤ u := hu ▸ by positivity
  have total : ∑ _z : Z, u = 1 := by simpa only [mass_unif, hu] using (unif Z).sum_mass
  have overlap {μ : Law Z} (h : Close δ μ (unif Z)) : 1 - δ ≤ ∑ z, min (μ.mass z) u := by
    have light := h.symm.pr_le (μ.mass · ≤ u)
    simp only [Law.pr_eq_sum, Finset.sum_filter, mass_unif, hu] at light
    have split (z) : min (μ.mass z) u = (if μ.mass z ≤ u then μ.mass z else 0) - (if μ.mass z ≤ u then u else 0) + u := by
      rw [_root_.min_def]
      split_ifs <;> ring
    simp only [split, Finset.sum_add_distrib, Finset.sum_sub_distrib, total]
    linarith
  have pointwise (z) : (min (ν.mass z) u + min (μ.mass z) u - u) * u ≤ ν.mass z * μ.mass z := by
    have := mul_le_mul (min_le_left (ν.mass z) u) (min_le_left (μ.mass z) u) (le_min (μ.mass_nonneg z) u0) (ν.mass_nonneg z)
    nlinarith [mul_nonneg (sub_nonneg.2 (min_le_right (ν.mass z) u)) (sub_nonneg.2 (min_le_right (μ.mass z) u))]
  rw [Law.ex_eq_sum_mass]
  refine le_trans ?_ (Finset.sum_le_sum fun z _ => pointwise z)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, total]
  exact mul_le_mul_of_nonneg_right (by linarith [overlap hμ, overlap hν]) u0

variable [Fintype X] [Nonempty X] {μ ν : Law (Perm X)}

/-- The whole cipher matches given plaintexts with given ciphertexts almost as often as a random function would. -/
theorem le_pr_matches (first : Randomizes δ μ) (second : Randomizes δ (ν.map (·⁻¹))) [Fintype ι] {x y : ι → X}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    (1 - 2 * (card ι ^ 2 * δ)) * (1 / card X ^ card ι) ≤ (ν * μ).pr fun π => ∀ i, π (x i) = y i := by
  classical
  have meet := le_pr_meet (first ι x hx) (second ι y hy)
  rw [Fintype.card_fun, Nat.cast_pow] at meet
  refine meet.trans_eq (ν.ex_congr fun g => ?_)
  change (μ.pr fun f => (fun i => f (x i)) = fun i => g.symm (y i)) = μ.pr fun f => ∀ i, g (f (x i)) = y i
  exact μ.pr_congr fun f => by simp only [funext_iff, Equiv.eq_symm_apply]

/-- **Two weak halves make a strong permutation,** against any attacker with `q` queries. -/
theorem two_halves (nonneg : 0 ≤ δ) (first : Randomizes δ μ) (second : Randomizes δ (ν.map (·⁻¹))) (q : ℕ) :
    QueryIndist q (2 * (q ^ 2 * δ) + q.choose 2 / card X) ((ν * μ).map bothWays) (idealPermutation X) := by
  classical
  refine QueryIndist.of_agrees (by positivity) fun τ short O hO agrees => ?_
  rw [pr_agrees_idealPermutation ⟨O, hO, agrees⟩]
  obtain ⟨σ, rfl⟩ := mem_support_law.1 hO
  replace agrees (p : knownPairs τ) : σ p.1.1 = p.1.2 := agrees_bothWays.1 agrees p.1 p.2
  have few := (card_knownPairs_le τ).trans short
  have real := le_pr_matches first second (x := fun p : knownPairs τ => p.1.1) (y := fun p => p.1.2)
    (fun p p' h => Subtype.ext (Prod.ext h (by rw [← agrees, ← agrees]; exact congrArg σ h)))
    fun p p' h => Subtype.ext (Prod.ext (σ.injective (by rw [agrees, agrees]; exact h)) h)
  have same : ((ν * μ).map bothWays).pr (Agrees · τ) = (ν * μ).pr fun π => ∀ p : knownPairs τ, π p.1.1 = p.1.2 :=
    (ν * μ).pr_congr fun π => agrees_bothWays.trans ⟨fun h p => h p.1 p.2, fun h p hp => h ⟨p, hp⟩⟩
  rw [Fintype.card_coe, ← same] at real
  -- What is left is arithmetic: `a` and `b` are the chances of `τ` for a uniform permutation and a uniform function.
  have combine {a b c e e' P : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (e0 : 0 ≤ e) (P0 : 0 ≤ P) (le : e' ≤ e)
      (ideal : (1 - c) * a ≤ b) (real : (1 - 2 * e') * b ≤ P) : (1 - (2 * e + c)) * a ≤ P := by
    obtain h | h := le_total 0 (1 - 2 * e)
    · nlinarith [mul_le_mul_of_nonneg_left ideal h, mul_le_mul_of_nonneg_right le b0, mul_nonneg (mul_nonneg e0 c0) a0]
    · nlinarith [mul_le_mul_of_nonneg_right h a0, mul_nonneg c0 a0]
  exact combine (by positivity) (by positivity) (by positivity) (by positivity) (Law.pr_nonneg _ _) (by gcongr)
    (switching_ratio (X := X) few) real

end SpnFromLpn.Feistel
