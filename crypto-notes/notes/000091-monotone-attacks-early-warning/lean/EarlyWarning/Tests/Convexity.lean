import EarlyWarning.Statements.Tests
import EarlyWarning.Tests.Averaging
import EarlyWarning.Tests.Trees
import Shared.LinearAlgebra.MeanValue

/-!
# The convexity of `Ψ` (Lemma 6.6)

By equation (6.1), `Γ` is built from the constant 1 by two operations: adding errors, and branching. Both preserve the two
inequalities for its derivatives that the paper proves by downward induction.
-/

noncomputable section
namespace EarlyWarning.Tests
open Real

/-- What the induction knows of `Γ` at one point. Here `Γ₁` and `Γ₂` are its derivatives with respect to `h ln 2`. -/
structure BoundsAt (R U : ℝ) (Γ Γ₁ Γ₂ : ℝ → ℝ) (h : ℝ) : Prop where
  first : HasDerivAt Γ (log 2 * Γ₁ h) h
  second : HasDerivAt Γ₁ (log 2 * Γ₂ h) h
  nonneg : 0 ≤ Γ h
  le_one : Γ h ≤ 1
  falls : Γ₁ h ≤ 0
  /-- `|Γ'| ≤ U Γ` -/
  slowly : -Γ₁ h ≤ U * Γ h
  /-- `Ψ'' ≥ 0` -/
  convex : 0 ≤ R ^ 2 * Γ h + 2 * R * Γ₁ h + Γ₂ h

/-- The induction hypothesis of Lemma 6.6. -/
def HasBounds (R U : ℝ) (Γ : ℝ → ℝ) : Prop := ∃ Γ₁ Γ₂, ∀ h, 0 ≤ h → BoundsAt R U Γ Γ₁ Γ₂ h

namespace HasBounds

variable {R U : ℝ} {Γ : ℝ → ℝ}

theorem one (R : ℝ) : HasBounds R 0 fun _ => 1 :=
  ⟨fun _ => 0, fun _ => 0, fun h _ => ⟨(hasDerivAt_const h 1).congr_deriv (by simp),
    (hasDerivAt_const h 0).congr_deriv (by simp), zero_le_one, le_rfl, le_rfl, by simp, by simpa using sq_nonneg R⟩⟩

/-- Surviving `b` more errors leaves `Ψ` as it is. -/
theorem add_errors (hΓ : HasBounds R U Γ) {b : ℝ} (hb : 0 ≤ b) : HasBounds (R + b) (U + b) fun h => 2 ^ (-h * b) * Γ h := by
  obtain ⟨Γ₁, Γ₂, bounds⟩ := hΓ
  refine ⟨fun h => 2 ^ (-h * b) * (Γ₁ h - b * Γ h), fun h => 2 ^ (-h * b) * (Γ₂ h - 2 * b * Γ₁ h + b ^ 2 * Γ h), fun h hh => ?_⟩
  obtain ⟨first, second, nonneg, le_one, falls, slowly, convex⟩ := bounds h hh
  have factor := ((hasDerivAt_neg' h).mul_const b).const_rpow two_pos
  have pos : (0 : ℝ) ≤ 2 ^ (-h * b) := by positivity
  have small : (2 : ℝ) ^ (-h * b) ≤ 1 := rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [mul_nonneg hh hb])
  exact
    { first := (factor.mul first).congr_deriv (by ring)
      second := (factor.mul (second.fun_sub (first.const_mul b))).congr_deriv (by ring)
      nonneg := mul_nonneg pos nonneg
      le_one := (mul_le_of_le_one_left nonneg small).trans le_one
      falls := mul_nonpos_of_nonneg_of_nonpos pos (by linarith [mul_nonneg hb nonneg])
      slowly := by linarith [mul_le_mul_of_nonneg_left slowly pos]
      convex := by linarith [mul_nonneg pos convex] }

/-- Branching replaces `y` by `Pr[Z ≥ 1]`, where `Z = Bin(n, y)`. In `Ψ''` this gains `R² Pr[Z ≥ 2]`, and loses at most
`2 U² Pr[Z = 2]`. -/
theorem branch {y : ℝ → ℝ} (hy : HasBounds R U y) (hU : 0 ≤ U) (short : 2 * U ^ 2 ≤ R ^ 2) (n : ℕ) :
    HasBounds R U fun h => 1 - (1 - y h) ^ n := by
  obtain ⟨y₁, y₂, bounds⟩ := hy
  refine ⟨fun h => n * (1 - y h) ^ (n - 1) * y₁ h,
    fun h => n * (1 - y h) ^ (n - 1) * y₂ h - 2 * (n.choose 2 * (1 - y h) ^ (n - 2)) * y₁ h ^ 2, fun h hh => ?_⟩
  obtain ⟨first, second, nonneg, le_one, falls, slowly, convex⟩ := bounds h hh
  have miss : 0 ≤ 1 - y h := sub_nonneg.2 le_one
  have F₁ : 0 ≤ n * (1 - y h) ^ (n - 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg miss _)
  have F₂ : 0 ≤ n.choose 2 * (1 - y h) ^ (n - 2) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg miss _)
  have pairs : (n.choose 2 * 2 : ℝ) = n * (n - 1 : ℕ) := by
    exact_mod_cast (n.choose_succ_right_eq 1).trans (by rw [Nat.choose_one_right])
  have total : (1 - y h) ^ n + n * (1 - y h) ^ (n - 1) * y h + n.choose 2 * (1 - y h) ^ (n - 2) * y h ^ 2 ≤ 1 := by
    have := (binomial n (y h)).pr_le_one (· ∈ Finset.range 3)
    simp only [Law.pr_mem, Finset.sum_range_succ, Finset.sum_range_zero, mass_binomial nonneg le_one, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.sub_zero, Nat.cast_one] at this
    linarith
  have two := mul_nonneg F₂ (sq_nonneg (y h))
  have square : y₁ h ^ 2 ≤ (U * y h) ^ 2 := neg_sq (y₁ h) ▸ pow_le_pow_left₀ (neg_nonneg.2 falls) slowly 2
  exact
    { first := (((first.const_sub 1).fun_pow n).const_sub 1).congr_deriv (by ring)
      second := ((((first.const_sub 1).fun_pow (n - 1)).const_mul (n : ℝ)).mul second).congr_deriv (by
        rw [show n - 1 - 1 = n - 2 from rfl]
        linear_combination log 2 * (1 - y h) ^ (n - 2) * y₁ h ^ 2 * pairs)
      nonneg := sub_nonneg.2 (pow_le_one₀ miss (sub_le_self 1 nonneg))
      le_one := sub_le_self 1 (pow_nonneg miss n)
      falls := mul_nonpos_of_nonneg_of_nonpos F₁ falls
      slowly := by
        generalize 1 - y h = z at *
        linarith [mul_le_mul_of_nonneg_left slowly F₁, mul_le_mul_of_nonneg_left total hU, mul_nonneg hU two]
      convex := by
        generalize 1 - y h = z at *
        linarith [mul_nonneg F₁ convex, mul_le_mul_of_nonneg_left total (sq_nonneg R), mul_le_mul_of_nonneg_left square F₂,
          mul_le_mul_of_nonneg_left short two] }

theorem decaysGently (hΓ : HasBounds R U Γ) (le : U ≤ R) : DecaysGently R Γ := by
  obtain ⟨Γ₁, Γ₂, bounds⟩ := hΓ
  have two : 0 < log 2 := log_pos one_lt_two
  have factor (h : ℝ) := ((hasDerivAt_id' h).mul_const R).const_rpow two_pos
  have first (h : ℝ) (hh : h ∈ Set.Ici 0) :
      HasDerivAt (fun h => 2 ^ (h * R) * Γ h) (log 2 * 2 ^ (h * R) * (R * Γ h + Γ₁ h)) h :=
    ((factor h).mul (bounds h hh).first).congr_deriv (by ring)
  have second (h : ℝ) (hh : h ∈ Set.Ici 0) : HasDerivAt (fun h => log 2 * 2 ^ (h * R) * (R * Γ h + Γ₁ h))
      (log 2 ^ 2 * 2 ^ (h * R) * (R ^ 2 * Γ h + 2 * R * Γ₁ h + Γ₂ h)) h :=
    (((factor h).const_mul (log 2)).mul (((bounds h hh).first.const_mul R).fun_add (bounds h hh).second)).congr_deriv (by ring)
  refine ⟨antitoneOn_of_hasDerivAt_nonpos (fun h hh => (bounds h hh).first)
      fun h hh => mul_nonpos_of_nonneg_of_nonpos two.le (bounds h hh).falls,
    monotoneOn_of_hasDerivAt_nonneg first fun h hh => mul_nonneg (by positivity) ?_,
    convexOn_of_hasDerivAt2_nonneg first second fun h hh => mul_nonneg (by positivity) (bounds h hh).convex⟩
  linarith [(bounds h hh).slowly, mul_le_mul_of_nonneg_right le (bounds h hh).nonneg]

end HasBounds

/-- The induction, with `U = v_L - v`. -/
theorem hasBounds_survival {v : ℕ} {generations : List Generation} (h : Admissible v generations) :
    ∃ U : ℝ, 0 ≤ U ∧ √2 * (v + U) ≤ t ∧ HasBounds (t - v) U (survival · v generations) := by
  have root : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  induction h with
  | @nil v short =>
    refine ⟨0, le_rfl, le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg t) ?_, .one _⟩
    rw [add_zero, mul_pow, root]
    exact_mod_cast short
  | @cons v gen later le _ ih =>
    obtain ⟨U, hU, short, bounds⟩ := ih
    have hb : (0 : ℝ) ≤ gen.errors - v := sub_nonneg.2 (Nat.cast_le.2 le)
    have bounds := bounds.add_errors hb
    rw [sub_add_sub_cancel] at bounds
    refine ⟨_, add_nonneg hU hb, by linarith, bounds.branch (add_nonneg hU hb) ?_ gen.branching⟩
    calc _ = (√2 * (U + (gen.errors - v))) ^ 2 := by rw [mul_pow, root]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg 2) (add_nonneg hU hb))
        (by linarith [le_mul_of_one_le_left (Nat.cast_nonneg v) (one_le_sqrt.2 one_le_two)]) 2

/-- **Lemma 6.6.** `Ψ_ℓ(h) = 2 ^ (h (t - v_ℓ)) Γ_ℓ(h)` is non-decreasing and convex. -/
theorem decaysGently_survival {v : ℕ} {generations : List Generation} (h : Admissible v generations) :
    DecaysGently (t - v) (survival · v generations) := by
  obtain ⟨U, hU, short, bounds⟩ := hasBounds_survival h
  exact bounds.decaysGently (by linarith [le_mul_of_one_le_left (add_nonneg (Nat.cast_nonneg v) hU) (one_le_sqrt.2 one_le_two)])

end EarlyWarning.Tests
