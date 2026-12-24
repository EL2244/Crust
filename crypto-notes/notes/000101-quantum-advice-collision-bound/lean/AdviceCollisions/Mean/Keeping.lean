import AdviceCollisions.Mean.Analysis
import CollisionMemory.Clusters.Dial

/-!
# The dial `Λ_ξ` (Sections 3.4 and 6.5)

At a setting `ξ ≥ 1`, keep each symbol with probability `1/ξ`, and write each kept symbol at `ξ` times its usual rate. At `ξ = 1`
this is the real experiment. We write down the probability of each input, by a formula that makes sense for every complex `ξ`, and
compute from it the mean of a character.
-/

noncomputable section
namespace AdviceCollisions
open Finset CollisionMemory
variable {X Γ : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ]

/-- The mean `F 0 + (F ξ - F 0) / ξ` of `F t`, where `t` is `ξ` with probability `1/ξ`, and otherwise `0`. -/
def keep (ξ : ℂ) (F : ℂ → ℂ) : ℂ := F 0 + dslope F 0 ξ

theorem keep_eq {ξ : ℂ} (ne : ξ ≠ 0) (F : ℂ → ℂ) : keep ξ F = F 0 + (F ξ - F 0) / ξ := by
  rw [keep, dslope_of_ne _ ne, slope_def_field, sub_zero]

theorem differentiable_keep {F : ℂ → ℂ} (entire : Differentiable ℂ F) : Differentiable ℂ (keep · F) :=
  (differentiable_dslope entire 0).const_add _

/-- The symbols are kept independently. So a product of means is a mean over the set of kept symbols. -/
theorem prod_keep {ξ : ℂ} (ne : ξ ≠ 0) (F : Γ → ℂ → ℂ) : ∏ y, keep ξ (F y) =
    ∑ kept : Γ → Bool, (∏ y, if kept y then 1 / ξ else 1 - 1 / ξ) * ∏ y, F y (if kept y then ξ else 0) := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum fun y (b : Bool) => (if b then 1 / ξ else 1 - 1 / ξ) * F y (if b then ξ else 0)]
  refine prod_congr rfl fun y _ => ?_
  simp only [keep_eq ne, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  ring

variable [Nonempty Γ] (c : Clusters Γ)

/-- What the symbol `y`, written at `t` times its usual rate, contributes to the probability that a position ends with `x`. A
larger symbol must not be written there, and `x` itself must be written unless the position starts with it. -/
def factor (y : Γ) (t : ℂ) (x : Γ) : ℂ :=
  (if x = y then c.base.pr (· ≤ y) - c.base.pr (· < y) * Complex.exp (-(t * c.rate y)) else 1) *
    if x < y then Complex.exp (-(t * c.rate y)) else 1

/-- The probability of the input `g` at the setting `ξ`. -/
def density (ξ : ℂ) (g : X → Γ) : ℂ := ∏ y, keep ξ fun t => ∏ j, factor c y t (g j)

/-- The mean `Λ_ξ(φ)` of `φ` at the setting `ξ`. -/
def dialMean (ξ : ℂ) (φ : (X → Γ) → ℂ) : ℂ := ∑ g, φ g * density c ξ g

@[fun_prop]
theorem differentiable_factor (y x : Γ) : Differentiable ℂ (factor c y · x) := by
  unfold factor
  split_ifs <;> fun_prop

/-- The mean is an entire function of the setting. -/
theorem differentiable_dialMean (φ : (X → Γ) → ℂ) : Differentiable ℂ (dialMean c · φ) :=
  .fun_sum fun g _ => .const_mul (.fun_finsetProd fun y _ => differentiable_keep (by fun_prop)) _

/-- A position ends with at most `a` if it starts so and no larger symbol is written there. -/
theorem sum_prod_factor (t : Γ → ℂ) (a : Γ) : ∑ x, (if x ≤ a then 1 else 0) * ∏ y, factor c y (t y) x =
    c.base.pr (· ≤ a) * ∏ y, if a < y then Complex.exp (-(t y * c.rate y)) else 1 := by
  -- The sum telescopes over every initial segment.
  have telescope (s : Finset Γ) (initial : ∀ x ∈ s, ∀ y ≤ x, y ∈ s) : ∑ x ∈ s, ∏ y, factor c y (t y) x =
      c.base.pr (· ∈ s) * ∏ y ∈ sᶜ, Complex.exp (-(t y * c.rate y)) := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert x s greatest ih =>
      have upto (y : Γ) : y ∈ insert x s ↔ y ≤ x :=
        ⟨fun h => (mem_insert.1 h).elim le_of_eq fun h => (greatest y h).le, initial x (mem_insert_self x s) y⟩
      have below (y : Γ) : y ∈ s ↔ y < x := ⟨greatest y, fun h => (mem_insert.1 ((upto y).2 h.le)).resolve_left h.ne⟩
      have new : x ∉ s := by simp [below]
      have above : univ.filter (x < ·) = (insert x s)ᶜ := by ext y; rw [mem_compl, upto]; simp
      rw [sum_insert new, ih fun y hy z le => (below z).2 (le.trans_lt (greatest y hy)), ← mul_prod_erase _ _ (mem_compl.2 new),
        ← compl_insert]
      simp only [factor, prod_mul_distrib, prod_ite_eq, mem_univ, ite_true, upto, below]
      rw [← prod_filter, above]
      ring
  have upto := telescope (univ.filter (· ≤ a)) fun x hx y le => by simpa using le.trans (mem_filter.1 hx).2
  simpa [sum_filter, prod_filter] using upto

/-- **The mean of a character.** It is `1` unless some symbol is written at a position that is exposed to it. -/
theorem dialMean_character {ξ : ℂ} (ne : ξ ≠ 0) (a : X → Γ) : dialMean c ξ (character a) =
    c.prior a * ∏ y, keep ξ fun t => Complex.exp (-(t * c.rate y)) ^ (exposed a y).card := by
  -- Once the kept symbols are fixed, the positions are independent.
  have fixed (t : Γ → ℂ) : ∑ g, character a g * ∏ y, ∏ j, factor c y (t y) (g j) =
      c.prior a * ∏ y, Complex.exp (-(t y * c.rate y)) ^ (exposed a y).card := calc
    _ = ∏ j, ∑ x, (if x ≤ a j then 1 else 0) * ∏ y, factor c y (t y) x := by
        rw [Fintype.prod_sum]
        exact sum_congr rfl fun g _ => by rw [prod_mul_distrib, Fintype.prod_boole, prod_comm, character]
    _ = _ := by
        simp only [sum_prod_factor, prod_mul_distrib, Clusters.prior, Complex.ofReal_prod]
        rw [prod_comm]
        simp only [← prod_filter, prod_const, exposed]
  simp only [dialMean, density, prod_keep ne, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun kept _ => ?_
  rw [mul_left_comm, ← fixed, mul_sum]
  exact sum_congr rfl fun g _ => mul_left_comm _ _ _

/-- The paper's definition of `Λ_ξ`. -/
theorem dialMean_eq {ξ : ℂ} (ne : ξ ≠ 0) (φ : (X → Γ) → ℂ) : dialMean c ξ φ =
    ∑ a, hat φ a * (c.prior a * ∏ y, (1 + (Complex.exp (ξ * (c.rate y * -(exposed a y).card)) - 1) / ξ)) := by
  have linear : dialMean c ξ φ = ∑ a, hat φ a * dialMean c ξ (character a) := by
    simp only [dialMean, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, sum_hat_mul]
  refine linear.trans (sum_congr rfl fun a _ => ?_)
  rw [dialMean_character c ne]
  congr 2
  refine prod_congr rfl fun y _ => ?_
  rw [keep_eq ne, zero_mul, neg_zero, Complex.exp_zero, one_pow, ← Complex.exp_nat_mul]
  ring_nf

/-- **The setting `ξ = 1` is the real experiment.** -/
theorem dialMean_one (φ : (X → Γ) → ℂ) : dialMean c 1 φ = (∑ g, φ g) / Fintype.card (X → Γ) := by
  simp only [dialMean_eq c one_ne_zero, one_mul, div_one, add_sub_cancel, ← Complex.exp_sum, c.prior_mul_exp, ← mul_div_assoc,
    ← sum_div, mul_sum]
  rw [sum_comm]
  simp only [sum_hat_mul]

end AdviceCollisions
