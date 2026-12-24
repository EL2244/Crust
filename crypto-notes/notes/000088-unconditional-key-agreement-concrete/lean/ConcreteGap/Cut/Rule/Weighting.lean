import Mathlib

/-!
# Weighted sums

Our bounds on probabilities are sums of non-negative terms over a lattice. They take values in `[0, ∞]`, so that sums can be
exchanged and terms omitted without a thought about convergence. A weighting is a measure with countable support, and because
of that support no function has to be measurable either.
-/

noncomputable section
namespace ConcreteGap
open scoped ENNReal

/-- Countably many points of `α` with non-negative weights, given by the weighted sum of each function. -/
structure Weighting (α : Type) where
  sum : (α → ℝ≥0∞) → ℝ≥0∞
  isSum : ∃ (ι : Type) (_ : Countable ι) (c : ι → ℝ≥0∞) (x : ι → α), ∀ f, sum f = ∑' i, c i * f (x i)

namespace Weighting
variable {α β ι : Type}

/-- One point, of weight one. -/
def point (a : α) : Weighting α where
  sum f := f a
  isSum := ⟨Unit, inferInstance, fun _ => 1, fun _ => a, by simp⟩

/-- Each `i` has the weight `c i`. -/
def of [Countable ι] (c : ι → ℝ≥0∞) : Weighting ι where
  sum f := ∑' i, c i * f i
  isSum := ⟨ι, inferInstance, c, id, fun _ => rfl⟩

/-- Each point `a` is replaced by the weighting `V a`. -/
def bind (W : Weighting α) (V : α → Weighting β) : Weighting β where
  sum f := W.sum fun a => (V a).sum f
  isSum := by
    obtain ⟨ι, _, c, x, hW⟩ := W.isSum
    choose κ countable d y hV using fun i => (V (x i)).isSum
    refine ⟨Σ i, κ i, inferInstance, fun k => c k.1 * d k.1 k.2, fun k => y k.1 k.2, fun f => ?_⟩
    simp only [ENNReal.tsum_sigma', hW, hV, mul_assoc, ENNReal.tsum_mul_left]

/-- Each point `a` moves to `g a`. -/
def map (W : Weighting α) (g : α → β) : Weighting β := W.bind fun a => point (g a)

/-- All pairs, with the products of the weights. -/
def prod (W : Weighting α) (V : Weighting β) : Weighting (α × β) := W.bind fun a => V.map fun b => (a, b)

/-- All weights are multiplied by `r`. -/
def scale (r : ℝ≥0∞) (W : Weighting α) : Weighting α where
  sum f := r * W.sum f
  isSum := by
    obtain ⟨ι, _, c, x, hW⟩ := W.isSum
    exact ⟨ι, inferInstance, fun i => r * c i, x, fun f => by simp only [hW, mul_assoc, ENNReal.tsum_mul_left]⟩

/-- The points that satisfy `p`. -/
def restrict (W : Weighting α) (p : α → Prop) [DecidablePred p] : Weighting α :=
  W.bind fun a => (point a).scale (if p a then 1 else 0)

variable (W : Weighting α) {f g : α → ℝ≥0∞}

@[simp] theorem sum_point (a : α) (f : α → ℝ≥0∞) : (point a).sum f = f a := rfl

@[simp] theorem sum_of [Countable ι] (c f : ι → ℝ≥0∞) : (of c).sum f = ∑' i, c i * f i := rfl

@[simp] theorem sum_bind (V : α → Weighting β) (f : β → ℝ≥0∞) : (W.bind V).sum f = W.sum fun a => (V a).sum f := rfl

@[simp] theorem sum_map (g : α → β) (f : β → ℝ≥0∞) : (W.map g).sum f = W.sum fun a => f (g a) := rfl

@[simp] theorem sum_prod (V : Weighting β) (f : α × β → ℝ≥0∞) :
    (W.prod V).sum f = W.sum fun a => V.sum fun b => f (a, b) := rfl

@[simp] theorem sum_scale (r : ℝ≥0∞) (f : α → ℝ≥0∞) : (W.scale r).sum f = r * W.sum f := rfl

@[simp] theorem sum_restrict (p : α → Prop) [DecidablePred p] (f : α → ℝ≥0∞) :
    (W.restrict p).sum f = W.sum fun a => if p a then f a else 0 := by simp [restrict]

theorem sum_congr (h : ∀ a, f a = g a) : W.sum f = W.sum g := congrArg _ (funext h)

theorem sum_mono (h : ∀ a, f a ≤ g a) : W.sum f ≤ W.sum g := by
  obtain ⟨ι, _, c, x, hW⟩ := W.isSum
  rw [hW, hW]
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (h _)

theorem sum_const_mul (r : ℝ≥0∞) (f : α → ℝ≥0∞) : (W.sum fun a => r * f a) = r * W.sum f := by
  obtain ⟨ι, _, c, x, hW⟩ := W.isSum
  simp only [hW, mul_left_comm _ r, ENNReal.tsum_mul_left]

theorem sum_mul_const (r : ℝ≥0∞) (f : α → ℝ≥0∞) : (W.sum fun a => f a * r) = W.sum f * r := by
  simp only [mul_comm _ r, sum_const_mul]

@[simp] theorem sum_zero : (W.sum fun _ => 0) = 0 := by simpa using W.sum_const_mul 0 0

theorem sum_add (f g : α → ℝ≥0∞) : (W.sum fun a => f a + g a) = W.sum f + W.sum g := by
  obtain ⟨ι, _, c, x, hW⟩ := W.isSum
  simp only [hW, mul_add, ENNReal.tsum_add]

theorem sum_tsum (f : α → ι → ℝ≥0∞) : (W.sum fun a => ∑' i, f a i) = ∑' i, W.sum fun a => f a i := by
  obtain ⟨κ, _, c, x, hW⟩ := W.isSum
  simp only [hW, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

theorem sum_finset (s : Finset ι) (f : α → ι → ℝ≥0∞) :
    (W.sum fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, W.sum fun a => f a i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => simp only [Finset.sum_cons, sum_add, ih]

theorem sum_comm (V : Weighting β) (f : α → β → ℝ≥0∞) :
    (W.sum fun a => V.sum fun b => f a b) = V.sum fun b => W.sum fun a => f a b := by
  obtain ⟨κ, _, c, x, hV⟩ := V.isSum
  simp only [hV, sum_tsum, sum_const_mul]

end Weighting

/-- A sum over the integers can be run backwards. -/
theorem tsum_reflect (c : ℤ) (f : ℤ → ℝ≥0∞) : ∑' i, f (c - i) = ∑' i, f i := (Equiv.subLeft c).tsum_eq f

/-- A sum over the integers contains the sums over its two halves. -/
theorem tsum_halves_le (f : ℤ → ℝ≥0∞) : ∑' i : ℕ, (f i + f (-1 - i)) ≤ ∑' i, f i := by
  simpa only [neg_add_rev, sub_eq_add_neg] using (tsum_nat_add_neg_add_one (f := f) ENNReal.summable).le

end ConcreteGap
