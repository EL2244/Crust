import TwoWeak.Definitions.Groups
import Shared.Probability.Basic

/-!
# Invariant means

All that Part II uses of the uniform distribution on a group is that its mean is linear, monotone and invariant on the
continuous functions. So one argument serves for the Haar integral and for the uniform law on a finite group, which is given the
discrete topology.
-/

noncomputable section
namespace TwoWeak

/-- A random element, given by its mean: `E f` is the expected value of `f` at the element. -/
abbrev Mean (G : Type) : Type := (G → ℝ) → ℝ

variable {G α : Type} [TopologicalSpace G]

theorem continuous_ex (μ : Law α) {f : α → G → ℝ} (h : ∀ a, Continuous (f a)) : Continuous fun g => μ.ex (f · g) := by
  simp only [Law.ex_eq_sum_support]
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (h a)

variable [Group G]

/-- `E f` behaves as the mean of `f` at a uniform element of `G`. -/
structure IsInvariantMean (E : Mean G) : Prop where
  const : ∀ c : ℝ, (E fun _ => c) = c
  add : ∀ {f f' : G → ℝ}, Continuous f → Continuous f' → (E fun g => f g + f' g) = E f + E f'
  const_mul : ∀ (c : ℝ) (f : G → ℝ), (E fun g => c * f g) = c * E f
  mono : ∀ {f f' : G → ℝ}, Continuous f → Continuous f' → (∀ g, f g ≤ f' g) → E f ≤ E f'
  invariant : ∀ {f : G → ℝ}, Continuous f → ∀ a b, (E fun g => f (a * g * b)) = E f

theorem isInvariantMean_unif [Finite G] : IsInvariantMean (unif G).ex where
  const := Law.ex_const _
  add _ _ := Law.ex_add _ _ _
  const_mul := Law.ex_const_mul _
  mono _ _ := Law.ex_mono _
  invariant {f} _ a b := ex_unif_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight b)) f

namespace IsInvariantMean
variable {E : Mean G} (hE : IsInvariantMean E) {f f' : G → ℝ}
include hE

theorem neg (f : G → ℝ) : (E fun g => -f g) = -E f := by simpa using hE.const_mul (-1) f

theorem sub (h : Continuous f) (h' : Continuous f') : (E fun g => f g - f' g) = E f - E f' := by
  simp only [sub_eq_add_neg]
  rw [hE.add (f' := fun g => -f' g) h h'.neg, hE.neg]

theorem le_const (h : Continuous f) {c : ℝ} (le : ∀ g, f g ≤ c) : E f ≤ c := (hE.mono h continuous_const le).trans_eq (hE.const c)

theorem const_le (h : Continuous f) {c : ℝ} (le : ∀ g, c ≤ f g) : c ≤ E f := (hE.const c).ge.trans (hE.mono continuous_const h le)

theorem abs_le (h : Continuous f) : |E f| ≤ E fun g => |f g| :=
  abs_le'.2 ⟨hE.mono h h.abs fun _ => le_abs_self _, (hE.neg f).ge.trans (hE.mono h.neg h.abs fun _ => neg_le_abs _)⟩

theorem abs_sub_le (h : Continuous f) (h' : Continuous f') {c : ℝ} (le : ∀ g, |f g - f' g| ≤ c) : |E f - E f'| ≤ c :=
  hE.sub h h' ▸ (hE.abs_le (h.sub h')).trans (hE.le_const (h.sub h').abs le)

/-- The mean absolute deviation is twice the paper's `dev`. -/
theorem abs_sub_mean (h : Continuous f) : (E fun g => |f g - E f|) = 2 * E fun g => max (f g - E f) 0 := by
  have parts (x : ℝ) : |x| = 2 * max x 0 - x := by grind
  simp only [parts]
  rw [hE.sub (by fun_prop) (by fun_prop), hE.sub h continuous_const, hE.const, sub_self, sub_zero, hE.const_mul]

theorem sum (s : Finset α) {f : α → G → ℝ} (h : ∀ a, Continuous (f a)) : (E fun g => ∑ a ∈ s, f a g) = ∑ a ∈ s, E (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hE.const 0
  | insert a s new ih =>
    simp only [Finset.sum_insert new]
    rw [hE.add (h a) (continuous_finsetSum _ fun a _ => h a), ih]

/-- The mean commutes with the average over an independent choice. -/
theorem ex_comm (μ : Law α) {f : α → G → ℝ} (h : ∀ a, Continuous (f a)) : (E fun g => μ.ex (f · g)) = μ.ex fun a => E (f a) := by
  simp only [Law.ex_eq_sum_support]
  rw [hE.sum μ.support (f := fun a g => μ.mass a * f a g) fun a => continuous_const.mul (h a)]
  simp only [hE.const_mul]

end IsInvariantMean

end TwoWeak
