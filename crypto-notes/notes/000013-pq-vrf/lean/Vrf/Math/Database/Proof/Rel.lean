import Vrf.Math.Database.Proof.Counted
import Quantum.Proof.Compressed.LiftReal
/-! # The bound in linear form

Rel x c C w t says that the root of x is at most t plus the root of w + C - c, in a form that sums and means keep. -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Finset
open scoped ENNReal
variable {x c C : ℝ≥0∞} {w w' t t' d : ℝ}

def Rel (x c C : ℝ≥0∞) (w t : ℝ) : Prop := c ≤ C ∧ ∀ l : ℝ, 0 < l →
  x + .ofReal (1 + l) * c ≤ .ofReal (1 + l) * (.ofReal w + C) + .ofReal ((1 + 1 / l) * t ^ 2)
theorem Rel.last (hw : 0 ≤ w) (h : x ≤ .ofReal ((√w + t) ^ 2)) (hc : c ≤ C) : Rel x c C w t := by
  refine ⟨hc, fun l hl => ?_⟩
  have a := sq_add_le_linear (x := √w) (y := t) hl
  rw [Real.sq_sqrt hw] at a
  have b := h.trans (ENNReal.ofReal_le_ofReal a)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)] at b
  rw [mul_add, add_right_comm]
  gcongr
theorem Rel.sum {ι : Type} [Fintype ι] {x c C : ι → ℝ≥0∞} {w t : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, Rel (x i) (c i) (C i) (w i) (t i))
    (ht : ∑ i, t i ^ 2 ≤ t' ^ 2) : Rel (∑ i, x i) (∑ i, c i) (∑ i, C i) (∑ i, w i) t' := by
  refine ⟨sum_le_sum fun i _ => (h i).1, fun l hl => ?_⟩
  have a := sum_le_sum (s := univ) fun i _ => (h i).2 l hl
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← mul_sum] at a
  refine a.trans ?_
  gcongr
theorem Rel.avg {β : Type} (p : PMF β) {x c' C : β → ℝ≥0∞} {w' : β → ℝ} (h : ∀ b ∈ p.support, Rel (x b) (c' b) (C b) (w' b) t)
    (h1 : c ≤ ∑' b, p b * c' b) (h2 : ∑' b, p b * .ofReal (w' b) + c ≤ .ofReal w + ∑' b, p b * c' b) :
    Rel (∑' b, p b * x b) c (∑' b, p b * C b) w t := by
  have m := weighted_le p fun b hb => (h b hb).1
  refine ⟨h1.trans m, fun l hl => ?_⟩
  have a := weighted_le p fun b hb => (h b hb).2 l hl
  simp only [mul_add, ENNReal.tsum_add, tsum_const, mul_left_comm (p _), ENNReal.tsum_mul_left] at a
  rw [mul_add, add_right_comm]
  refine cancel (a.trans_eq (add_right_comm ..)) ?_ (mul_le_mul_right m _)
  rw [add_right_comm, ← mul_add, add_right_comm, ← mul_add]
  gcongr
theorem Rel.gain (hw : 0 ≤ w) (hw' : 0 ≤ w') (hd : 0 ≤ d) (ht : 0 ≤ t') (h1 : √w' ≤ √w + d) (h2 : t' + d ≤ t)
    (h : Rel x c C w' t') : Rel x c C w t := by
  by_cases hC : C = ⊤
  · refine ⟨h.1, fun l hl => ?_⟩
    rw [hC, add_top, ENNReal.mul_top (by simp; linarith), top_add]; exact le_top
  obtain ⟨y, rfl⟩ := exists_add_of_le h.1
  have hc : c ≠ ⊤ := fun e => hC (by simp [e])
  have hy : y ≠ ⊤ := fun e => hC (by simp [e])
  have y0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  have lin (l : ℝ) (hl : 0 < l) : x ≤ .ofReal ((1 + l) * (w' + y.toReal) + (1 + 1 / l) * t' ^ 2) := by
    have a := h.2 l hl
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hw' y0,
      ENNReal.ofReal_toReal hy]
    refine (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)).1 (a.trans_eq ?_)
    ring
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lin 1 one_pos)
  have r := sqrt_le_of_linear (x := x.toReal) (add_nonneg hw' y0) (sq_nonneg t') fun l hl =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (lin l hl)
  have s := Compressed.sqrt_shift w w' d _ hw hw' hd y0 h1
  rw [Real.sqrt_sq ht] at r
  have k := Rel.last (x := x) (c := 0) (C := 0) (t := t) (add_nonneg hw y0) (by
    rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.1 (show √x.toReal ≤ _ by linarith)).2) le_rfl
  refine ⟨h.1, fun l hl => ?_⟩
  have a := k.2 l hl
  rw [mul_zero, add_zero, add_zero, ENNReal.ofReal_add hw y0, ENNReal.ofReal_toReal hy] at a
  refine (add_le_add a le_rfl).trans_eq ?_
  ring
/-- The linear form gives the root form. -/
theorem root_of_linear {c : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (h : ∀ l : ℝ, 0 < l → x ≤ .ofReal (1 + l) * .ofReal c + .ofReal ((1 + 1 / l) * t ^ 2)) : x.toReal ≤ (t + √c) ^ 2 := by
  have r := sqrt_le_of_linear (x := x.toReal) hc (sq_nonneg t) fun l hl => ENNReal.toReal_le_of_le_ofReal (by positivity) (by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]; exact h l hl)
  rw [Real.sqrt_sq ht, add_comm] at r
  exact (Real.sqrt_le_iff.1 r).2
end Vrf.Database
