import HypercubeSlicing.Definitions
import Shared.Probability.Basic

/-!
# Exponents chosen by coin tosses (Section 3.1)

Each exponent starts at `A` and is lowered by one for each tail before the first head. One more tail costs a factor of 2,
and if `2 ^ A ≥ 64 m` it is unlikely that any of the `m` exponents falls to 0. These are the two properties (3.2).
-/

noncomputable section

namespace HypercubeSlicing

open Finset

variable {m : ℕ}

/-! ## Lowering one exponent -/

theorem sub_e_apply (k : Fin m → ℕ) (g h : Fin m) : (k - e g) h = if h = g then k h - 1 else k h := by
  split_ifs with same <;> simp [same]

theorem AllPositive.e_le {k : Fin m → ℕ} (hk : AllPositive k) (g : Fin m) : e g ≤ k :=
  update_le_iff.2 ⟨hk g, fun _ _ => Nat.zero_le _⟩

theorem eq_of_sub_e_eq {k l : Fin m → ℕ} {g : Fin m} (hk : AllPositive k) (hl : AllPositive l) :
    k - e g = l - e g → k = l :=
  tsub_inj_left (hk.e_le g) (hl.e_le g)

/-! ## One exponent -/

/-- Start from `A` and toss a coin until it shows heads, subtracting one for every tail and stopping at 0. -/
def tossDown : ℕ → Law ℕ
  | 0 => .pure 0
  | A + 1 => (unif Bool).bind fun heads => if heads then .pure (A + 1) else tossDown A

/-- The value `j ∈ [A]` has probability `2 ^ (j - 1 - A)`, and the value 0 has probability `2 ^ (-A)`. -/
theorem mass_tossDown (A j : ℕ) : (tossDown A).mass j = if j ≤ A then 2 ^ (j - 1) / 2 ^ A else 0 := by
  induction A with
  | zero => cases j <;> simp [tossDown, Law.mass_pure]
  | succ A ih =>
    simp only [tossDown, Law.mass_bind, ex_unif_bool, Bool.false_eq_true, ite_false, ite_true, ih, Law.mass_pure]
    obtain below | rfl | above := lt_trichotomy j (A + 1)
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), add_zero, div_div, pow_succ]
    · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl, Nat.add_sub_cancel, pow_succ, ← div_div,
        div_self (by positivity), zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero, zero_div]

theorem mass_tossDown_le (A j : ℕ) : (tossDown A).mass j ≤ 2 * (tossDown A).mass (j - 1) := by
  rw [mass_tossDown A j]
  split_ifs with h
  · rw [mass_tossDown, ite_eq_left (by omega), ← mul_div_assoc, ← pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
  · exact mul_nonneg zero_le_two (Law.mass_nonneg _ _)

theorem le_of_mem_support_tossDown {A j : ℕ} (h : j ∈ (tossDown A).support) : j ≤ A := by
  by_contra above
  exact Law.mem_support.1 h (by rw [mass_tossDown, ite_eq_right above])

/-! ## All the exponents -/

/-- The distribution `ν` of the paper: each of the `m` exponents has a coin of its own. -/
def coinTosses (m A : ℕ) : Law (Fin m → ℕ) := (tossDown A).iid (Fin m)

/-- **The two properties (3.2).** -/
theorem admissible_coinTosses {A : ℕ} (large : 64 * (m : ℝ) ≤ 2 ^ A) : Admissible (coinTosses m A) where
  positive := by
    have each (g : Fin m) : (coinTosses m A).pr (· g = 0) ≤ 1 / 2 ^ A := by
      rw [coinTosses, Law.pr_pi_apply (fun _ => tossDown A) g (· = 0), ← Law.mass_def, mass_tossDown]
      simp
    have some : (coinTosses m A).pr (¬AllPositive ·) ≤ 1 / 64 :=
      calc _ = (coinTosses m A).pr (∃ g, · g = 0) := Law.pr_congr _ fun k => by simp [AllPositive]
        _ ≤ Fintype.card (Fin m) * (1 / 2 ^ A) := Law.pr_exists_le_card_mul_const _ each
        _ ≤ 1 / 64 := by rw [Fintype.card_fin, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    rw [Law.pr_not] at some
    linarith
  mass_le k _ g := by
    simp only [coinTosses, Law.mass_pi, ← mul_prod_erase univ _ (mem_univ g), ← mul_assoc]
    refine mul_le_mul ?_ (prod_congr rfl fun h hh => ?_).le (prod_nonneg fun _ _ => Law.mass_nonneg _ _)
      (mul_nonneg zero_le_two (Law.mass_nonneg _ _))
    · rw [sub_e_apply, ite_eq_left rfl]
      exact mass_tossDown_le A (k g)
    · rw [sub_e_apply, ite_eq_right (ne_of_mem_erase hh)]

theorem expectedDegree_coinTosses_le (m A : ℕ) : expectedDegree (coinTosses m A) ≤ m * A :=
  Law.ex_le_const_support _ fun k hk =>
    calc ∑ g, (k g : ℝ) ≤ ∑ _g : Fin m, (A : ℝ) :=
          sum_le_sum fun g _ => Nat.cast_le.2 (le_of_mem_support_tossDown (Law.mem_support_pi.1 hk g))
      _ = m * A := by simp

end HypercubeSlicing
