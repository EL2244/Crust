import ConcreteGap.Halves.RandomColoring
import ConcreteGap.Halves.Variances
import ConcreteGap.Halves.Deviations

/-!
# How much a turn fluctuates

What a turn reveals differs from its expected value by the fluctuation of the whole cut, by the imbalance between the halves,
and by a deviation that comes from the boxes in and after the interval. Here are the tail bounds for these, and for the colors
of the gates that one stage takes over from another.
-/

noncomputable section
namespace ConcreteGap.BoxGraph
open Finset Classical

variable {V E : Type} [Fintype V]

/-- A bound on twice the expected number of bits that a turn reveals. -/
def expected (G : BoxGraph V E) (c δ : ℝ) (a b d : ℕ) : ℝ :=
  (1 - δ) * G.after G.inputs 0 - 0.38 * G.unread d + 0.667 * (G.after G.gates a - G.after G.gates b) +
    2 * c / 3 * (G.after G.inDegree 0 - G.after G.inDegree b)

namespace RandomColoring
variable {G : BoxGraph V E} {c q s : ℝ} {Λ : ℚ} (R : G.RandomColoring c (Λ * q))

/-- A linear function of the colors. -/
def linear (b : V → ℝ) (x : R.Ω) : ℝ := ∑ v, b v * colorSign (R.color x v)

theorem linear_flip (b : V → ℝ) (x : R.Ω) : R.linear b (R.flip x) = -R.linear b x := by
  simp [linear, R.color_flip, colorSign_not]

theorem ex_linear (b : V → ℝ) : R.μ.ex (R.linear b) = 0 := by
  have := R.μ.ex_map R.flip (R.linear b)
  rw [R.symmetric, R.μ.ex_congr (R.linear_flip b), R.μ.ex_neg] at this
  linarith

/-- The difference between the hidden bits of the two halves, if a fraction `δ` of the inputs is given away. -/
def imbalance (δ : ℝ) : R.Ω → ℝ := R.linear fun v => (1 - δ) * G.inputs v - G.flow 0 v / 2

/-- The deviation, in favor of the half `side`, that depends on the interval. -/
def luck (side : Bool) (a b d : ℕ) (x : R.Ω) : ℝ :=
  R.unused b x - R.μ.ex (R.unused b) + colorSign side * R.linear (G.lateWeight a b d) x

/-- What a turn reveals, against what is expected. One imbalance serves for all fractions `δ ≤ δmax`. -/
theorem two_mul_revealed_le (valid : G.Valid) {δ δmax : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ δmax) (small : δmax ≤ 1 / 20) {x : R.Ω}
    (possible : x ∈ R.μ.support) (side : Bool) (a b d : ℕ) :
    2 * G.revealed δ (R.color x) side a b d ≤ G.expected c δ a b d + (R.unused 0 x - R.μ.ex (R.unused 0)) +
      δmax / 2 * |R.linear (G.inputs ·) x| - colorSign side * R.imbalance (δmax / 2) x - R.luck side a b d x := by
  have split : ∑ v, ((1 - δ) * G.inputs v - G.flow 0 v / 2) * colorSign (R.color x v) =
      R.imbalance (δmax / 2) x + (δmax / 2 - δ) * R.linear (G.inputs ·) x := by
    simp only [imbalance, linear, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  have error : |colorSign side * ((δmax / 2 - δ) * R.linear (G.inputs ·) x)| ≤ δmax / 2 * |R.linear (G.inputs ·) x| := by
    rw [abs_mul, abs_mul, abs_colorSign, one_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hδ.2], by linarith [hδ.1]⟩) (abs_nonneg _)
  have decomposition := valid.two_mul_revealed_le (hδ.2.trans small) (R.color x) side a b d
  rw [split] at decomposition
  rw [expected, luck, linear.eq_def R (G.lateWeight a b d)]
  linarith [R.cut_le x possible b, R.mean_le b, (abs_le.1 error).1]

variable (tidy : G.Tidy s) (hΛ : 0 < Λ) (hq : 0 < q) {t : Tail} {a b d e : ℕ}
include tidy hΛ hq

/-- One stage is rarely very unlucky. -/
theorem stage_tail (hα : 0 < t.α) (side : Bool) (hab : a ≤ b) (hbd : b ≤ d) :
    R.μ.ex (fun x => max (-R.luck side a b d x - (t.α * G.stageSpread s a b d + t.offset Λ * q)) 0) ≤ t.excess Λ * q := by
  have concentrated := R.concentrated 0 b 0 (fun v => colorSign side * G.lateWeight a b d v) le_rfl
  simp only [zero_mul, zero_add, abs_mul, abs_colorSign, one_mul, mul_assoc (colorSign side), ← mul_sum] at concentrated
  refine le_trans (R.μ.ex_mono fun x => max_le_max ?_ le_rfl) <|
    t.ex_shortfall_le (X := fun x => R.unused b x + colorSign side * R.linear (G.lateWeight a b d) x) hα hΛ hq <|
      concentrated.mono (mul_le_mul_of_nonneg_left (tidy.stage_variance_le hab hbd) (by positivity))
  rw [R.μ.ex_add, R.μ.ex_const_mul, R.ex_linear, luck]
  linarith

/-- A pair of stages is much less so. -/
theorem pair_tail (hα : 0 < t.α) (hab : a ≤ b) (hbd : b ≤ d) (hde : d ≤ e) :
    R.μ.ex (fun x => max (-(15 / 16 * R.luck true b d e x + R.luck false a b d x) -
      (t.α * G.pairSpread s a b d + t.offset Λ * q)) 0) ≤ t.excess Λ * q := by
  let weight v := 15 / 16 * G.lateWeight b d e v - G.lateWeight a b d v
  refine le_trans (R.μ.ex_mono fun x => max_le_max ?_ le_rfl) <|
    t.ex_shortfall_le (X := fun x => 15 / 16 * R.unused d x + R.unused b x + R.linear weight x) hα hΛ hq <|
      (R.concentrated d b (15 / 16) weight (by norm_num)).mono <|
        mul_le_mul_of_nonneg_left (tidy.pair_variance_le hab hbd hde) (by positivity)
  have : R.linear weight x = 15 / 16 * R.linear (G.lateWeight b d e) x - R.linear (G.lateWeight a b d) x := by
    simp only [linear, weight, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  rw [R.μ.ex_add, R.μ.ex_add, R.μ.ex_const_mul, R.ex_linear, luck, luck, show colorSign true = 1 from rfl,
    show colorSign false = -1 from rfl]
  linarith

/-- **Taking over gates.** However far the interval of the color `true` is extended back from `b`, it takes nearly as many
gates from the other color as it adds of its own. -/
theorem takeover_tail (n a b : ℕ) : ∃ Z : R.Ω → ℝ, (∀ x, 0 ≤ Z x) ∧ R.μ.ex Z ≤ 181 * (Tail.excess ⟨1 / 50, n⟩ Λ * q) ∧
    ∀ (τ : Set.Icc a b) x,
      1.334 * (15 / 16 * (G.work (R.color x) true τ - G.work (R.color x) true b) -
          (G.work (R.color x) false τ - G.work (R.color x) false b)) ≤
        0.0335 * (G.after G.bulk a - G.after G.bulk b) + Tail.offset ⟨1 / 50, n⟩ Λ * q + 27 * (Λ * q) + Z x := by
  have scale : 0 < Λ * q := by positivity
  -- The level of a time is the number of gates taken over, in units of `20 Λ q`.
  obtain ⟨level, lower, upper⟩ : ∃ level : Set.Icc a b → ℕ,
      (∀ τ, level τ * (20 * (Λ * q)) ≤ G.after G.gates τ - G.after G.gates b) ∧
        ∀ τ : Set.Icc a b, G.after G.gates τ - G.after G.gates b < (level τ + 1) * (20 * (Λ * q)) :=
    ⟨fun τ => ⌊(G.after G.gates τ - G.after G.gates b) / (20 * (Λ * q))⌋₊,
      fun τ => (le_div_iff₀ (by positivity)).1 <|
        Nat.floor_le (div_nonneg (sub_nonneg.2 (G.after_antitone _ τ.2.2)) (by positivity)),
      fun τ => (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨top, bounded⟩ := (Set.finite_range level).bddAbove
  refine exists_bound_of_levels level (top + 1) (by rw [Tail.excess]; push_cast; positivity)
    (fun τ => by have := bounded ⟨τ, rfl⟩; omega) (fun σ τ same x => ?_) fun τ => ?_
  · have sum (τ) : G.work (R.color x) true τ + G.work (R.color x) false τ = G.after G.gates τ := by
      have red := G.two_mul_work (R.color x) true τ
      have blue := G.two_mul_work (R.color x) false τ
      rw [show colorSign false = -colorSign true from colorSign_not true] at blue
      linarith
    have lowerσ := same ▸ lower σ
    have upperσ := same ▸ upper σ
    have antitone (side) : Antitone (G.work (R.color x) side) := G.after_antitone _
    rcases le_total σ.1 τ.1 with h | h <;>
      linarith only [sum σ, sum τ, antitone true h, antitone false h, lowerσ, upperσ, lower τ, upper τ, scale]
  · let weight v : ℝ := 0.667 * 31 / 16 * (G.isLate τ v * G.gates v - G.isLate b v * G.gates v)
    have variance : ∑ v, weight v ^ 2 ≤
        1.675 * (G.after G.gates τ - G.after G.gates b + (G.after G.bulk τ - G.after G.bulk b)) := by
      simp only [← sum_isLate_mul, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun v _ => ?_
      have := τ.2.2
      simp only [weight, isLate]
      split_ifs <;> first | omega | (push_cast; linarith only [tidy.valid.gates_sq_le v, sq_nonneg (G.gates v : ℝ)])
    refine le_trans (R.μ.ex_mono fun x => max_le_max ?_ le_rfl) <|
      (Tail.ex_excess_le ⟨1 / 50, n + level τ / 40⟩ (X := R.linear weight) (by norm_num) hΛ hq <|
        (R.balanced weight).mono (mul_le_mul_of_nonneg_left variance scale.le)).trans_eq ?_
    · have split : R.linear weight x = 0.667 * 31 / 16 * (∑ v, G.isLate τ v * G.gates v * colorSign (R.color x v) -
          ∑ v, G.isLate b v * G.gates v * colorSign (R.color x v)) := by
        simp only [linear, weight, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun v _ => by ring
      have red := G.two_mul_work (R.color x) true
      have blue := G.two_mul_work (R.color x) false
      rw [show colorSign true = 1 from rfl] at red
      rw [show colorSign false = -1 from rfl] at blue
      have steps : (40 * (level τ / 40 : ℕ) : ℝ) ≤ level τ := by exact_mod_cast Nat.mul_div_le _ _
      generalize level τ / 40 = j at steps ⊢
      have offset (n) : (Tail.offset ⟨1 / 50, n⟩ Λ : ℝ) = 6.25 * Λ * n := by rw [Tail.offset]; push_cast; ring
      rw [R.ex_linear, split, offset, offset, Nat.cast_add]
      linarith only [red τ, red b, blue τ, blue b, lower τ, mul_le_mul_of_nonneg_right steps scale.le,
        mul_nonneg (Nat.cast_nonneg j) scale.le, G.after_antitone G.bulk τ.2.1]
    · simp only [Tail.excess, pow_add]
      push_cast
      ring

end RandomColoring
end ConcreteGap.BoxGraph
