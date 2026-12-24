import Shared.Probability.Basic
/-!
# Two ways to compare probabilities

A typical step of the quantum proof moves a probability only a little, and moves its square root only a
little. The first bound serves for the attacker's answer, and the second for rare events.
-/
namespace ShannonKEM.KEM

/-- The probabilities `p` and `q` differ by at most `d`, and so do their square roots. -/
structure Near (d p q : ℝ) : Prop where
  abs_le : |p - q| ≤ d
  abs_sqrt_le : |√p - √q| ≤ d

namespace Near
variable {d d' p q r : ℝ} {α : Type*}

theorem of_eq (h : p = q) (hd : 0 ≤ d) : Near d p q := ⟨by simpa [h], by simpa [h]⟩

theorem symm (h : Near d p q) : Near d q p :=
  ⟨abs_sub_comm p q ▸ h.abs_le, abs_sub_comm (√p) (√q) ▸ h.abs_sqrt_le⟩

theorem mono (h : Near d p q) (le : d ≤ d') : Near d' p q := ⟨h.1.trans le, h.2.trans le⟩

theorem trans (h : Near d p q) (h' : Near d' q r) : Near (d + d') p r :=
  ⟨(abs_sub_le p q r).trans (add_le_add h.1 h'.1), (abs_sub_le _ (√q) _).trans (add_le_add h.2 h'.2)⟩

theorem sqrt_le (h : Near d p q) : √p ≤ √q + d := by linarith [le_of_abs_le h.abs_sqrt_le]

/-- A difference of `d²` moves the square root by at most `d`. -/
theorem of_abs_le_sq (hp : 0 ≤ p) (hq : 0 ≤ q) (h0 : 0 ≤ d) (h1 : d ≤ 1) (h : |p - q| ≤ d ^ 2) :
    Near d p q := by
  have side {a b : ℝ} (hb : 0 ≤ b) (h : a - b ≤ d ^ 2) : √a - √b ≤ d := by
    have : √a ≤ √((√b + d) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b])
    rw [Real.sqrt_sq (by positivity)] at this
    linarith
  exact ⟨h.trans (by nlinarith),
    abs_sub_le_iff.2 ⟨side hq (abs_sub_le_iff.1 h).1, side hp (abs_sub_le_iff.1 h).2⟩⟩

/-- Minkowski's inequality: a bound on square roots survives taking the mean. -/
theorem sqrt_ex_le (μ : Law α) {p q e : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (he : ∀ a, 0 ≤ e a) (h : ∀ a, √(p a) ≤ √(q a) + √(e a)) :
    √(μ.ex p) ≤ √(μ.ex q) + √(μ.ex e) := by
  have cs : μ.ex (fun a => √(q a) * √(e a)) ≤ √(μ.ex q) * √(μ.ex e) := by
    rw [← Real.sqrt_mul (μ.ex_nonneg _ hq)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    simpa only [Real.sq_sqrt (hq _), Real.sq_sqrt (he _)] using
      μ.ex_mul_sq_le (fun a => √(q a)) fun a => √(e a)
  have : μ.ex p ≤ μ.ex fun a => q a + e a + 2 * (√(q a) * √(e a)) := μ.ex_mono fun a => by
    nlinarith [h a, Real.sq_sqrt (hp a), Real.sq_sqrt (hq a), Real.sq_sqrt (he a), Real.sqrt_nonneg (p a)]
  rw [μ.ex_add, μ.ex_add, μ.ex_const_mul] at this
  rw [← Real.sqrt_sq (show 0 ≤ √(μ.ex q) + √(μ.ex e) by positivity)]
  exact Real.sqrt_le_sqrt (by
    nlinarith [Real.sq_sqrt (μ.ex_nonneg _ hq), Real.sq_sqrt (μ.ex_nonneg _ he)])

theorem ex (μ : Law α) {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hd : 0 ≤ d)
    (h : ∀ a, Near d (p a) (q a)) : Near d (μ.ex p) (μ.ex q) := by
  have side {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (h : ∀ a, Near d (p a) (q a)) :
      μ.ex p - μ.ex q ≤ d ∧ √(μ.ex p) - √(μ.ex q) ≤ d := by
    have linear : μ.ex (fun a => p a - q a) ≤ μ.ex fun _ => d :=
      μ.ex_mono fun a => le_of_abs_le (h a).abs_le
    have root := sqrt_ex_le μ hp hq (fun _ => sq_nonneg d) fun a => by
      rw [Real.sqrt_sq hd]; exact (h a).sqrt_le
    rw [μ.ex_sub, μ.ex_const] at linear
    rw [μ.ex_const, Real.sqrt_sq hd] at root
    exact ⟨linear, by linarith⟩
  have up := side hp hq h
  have down := side hq hp fun a => (h a).symm
  exact ⟨abs_sub_le_iff.2 ⟨up.1, down.1⟩, abs_sub_le_iff.2 ⟨up.2, down.2⟩⟩

end Near
end ShannonKEM.KEM
