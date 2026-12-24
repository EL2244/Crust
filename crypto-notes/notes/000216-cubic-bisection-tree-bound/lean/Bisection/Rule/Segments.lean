import Bisection.Rule.Local
import Bisection.Rule.Rounds

/-! # Many rounds from three inequalities

The paper computes all 240 rounds, which would take the kernel a long time. But a round is a quadratic map, since a
vertex hears two independent messages, and in the later rounds the masses move almost in a straight line.

Write `t` for the point `p + t (q - p)`. Suppose that a round leads from `p` to at least `a₀`, from `q` to at least
`a₂`, and from `p` in one branch and `q` in the other to at least `a₁`. Then it leads from any `t` between 0 and 1 to at
least `(1 - t)² a₀ + 2 t (1 - t) a₁ + t² a₂`. So along the segment we only have to follow one real number. Here `a₂` is
larger than 1, since a round moves on from `q`. So this number passes 1 after finitely many rounds, and we stop
there. -/

noncomputable section

open Finset

namespace Bisection

/-- The point `t` of the line from `p` to `q`. -/
def blend (p q : Masses) (t : ℝ) : Masses := fun m x z => (1 - t) * p m x z + t * q m x z

variable {c : Bool} {k : ℕ} {p q : Masses} {a₀ a₁ a₂ : ℝ}

@[simp] theorem blend_zero (p q : Masses) : blend p q 0 = p := by
  funext m x z
  simp [blend]

@[simp] theorem blend_one (p q : Masses) : blend p q 1 = q := by
  funext m x z
  simp [blend]

theorem massFrom_blend (p q : Masses) (t : ℝ) (m x z : ℤ) :
    massFrom (blend p q t) m x z = (1 - t) * massFrom p m x z + t * massFrom q m x z := by
  simp only [massFrom, blend, sum_add_distrib, mul_sum]

/-- A round treats the two branches alike. -/
theorem nextFrom_comm (c : Bool) (p q : Masses) : nextFrom c p q = nextFrom c q p := by
  have swap (l : Label) (a b x y : ℤ) : viewMass p q (l, a, b) x y = viewMass q p (l, b, a) x y := by
    simp only [viewMass, vertexSum]
    rw [sum_comm]
    exact sum_congr rfl fun x' _ => sum_congr rfl fun x'' _ => by rw [add_comm x'' x']; ring
  funext m x z
  simp only [nextFrom, views, sum_product]
  congr 2
  funext x y
  refine sum_congr rfl fun l _ => sum_comm.trans (sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_)
  rw [swap, show View.sends c (l, a, b) = View.sends c (l, b, a) from Ψ_comm ..]

/-- A round is affine in each branch. -/
theorem nextFrom_blend (c : Bool) (p q r : Masses) (t : ℝ) (m x z : ℤ) :
    nextFrom c (blend p q t) r m x z = (1 - t) * nextFrom c p r m x z + t * nextFrom c q r m x z := by
  have heard (l : Label) (a x z : ℤ) :
      heardBy l (blend p q t) a x z = (1 - t) * heardBy l p a x z + t * heardBy l q a x z := by
    cases l <;> simp only [heardBy, blend] <;> ring
  have view (v : View) (x y : ℤ) :
      viewMass (blend p q t) r v x y = (1 - t) * viewMass p r v x y + t * viewMass q r v x y := by
    simp only [viewMass, vertexSum, heard, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold nextFrom
  split
  · ring
  · simp only [arcSum, view, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The three inequalities. -/
structure IsSegment (c : Bool) (p q : Masses) (a₀ a₁ a₂ : ℝ) : Prop where
  first : LeadsTo c p p (blend p q a₀)
  mixed : LeadsTo c p q (blend p q a₁)
  last : LeadsTo c q q (blend p q a₂)

/-- Where a round takes the point `t`. -/
def nextPoint (a₀ a₁ a₂ t : ℝ) : ℝ := (1 - t) ^ 2 * a₀ + 2 * t * (1 - t) * a₁ + t ^ 2 * a₂

/-- The three inequalities give (7.7) at every point of the segment. -/
theorem IsSegment.leadsTo (h : IsSegment c p q a₀ a₁ a₂) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    LeadsTo c (blend p q t) (blend p q t) (blend p q (nextPoint a₀ a₁ a₂ t)) := by
  intro m hm x z
  have first := mul_le_mul_of_nonneg_left (h.first m hm x z) (sq_nonneg (1 - t))
  have mixed := mul_le_mul_of_nonneg_left (h.mixed m hm x z) (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
  have last := mul_le_mul_of_nonneg_left (h.last m hm x z) (sq_nonneg t)
  rw [nextFrom_blend, nextFrom_comm c p, nextFrom_comm c q, nextFrom_blend, nextFrom_blend, nextFrom_comm c q p]
  simp only [massFrom_blend, nextPoint] at first mixed last ⊢
  linarith

/-- If `p` is below round `k`, then the point that is reached in `n` steps is below round `k + n`. -/
theorem IsSegment.isBelow (h : IsSegment c p q a₀ a₁ a₂) (hp : IsBelow c k p) (q₀ : ∀ m x z, 0 ≤ q m x z) {t : ℕ → ℝ}
    (start : t 0 = 0) (inside : ∀ n, 0 ≤ t n ∧ t n ≤ 1) (steps : ∀ n, t (n + 1) ≤ nextPoint a₀ a₁ a₂ (t n)) (n : ℕ) :
    IsBelow c (k + n) (blend p q (t n)) := by
  induction n with
  | zero => rwa [start, blend_zero]
  | succ n ih =>
    obtain ⟨t₀, t₁⟩ := inside (n + 1)
    refine ⟨fun m x z => add_nonneg (mul_nonneg (sub_nonneg.2 t₁) (hp.nonneg ..)) (mul_nonneg t₀ (q₀ ..)),
      fun m hm x z => ?_⟩
    -- The new point lies between 0 and the point that the round leads to, and both of these are below.
    have near := (hp.mono (j := k + n + 1) (by omega)).le m hm x z
    have far := (h.leadsTo (inside n) m hm x z).trans (ih.nextFrom_le m x z)
    rw [massFrom_blend] at far
    rw [massFrom_blend, ← add_assoc]
    rcases le_total (massFrom p m x z) (massFrom q m x z) with up | down
    · linarith [mul_le_mul_of_nonneg_right (steps n) (sub_nonneg.2 up)]
    · linarith [mul_le_mul_of_nonneg_left down t₀]

end Bisection
