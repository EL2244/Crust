import ShannonKEM.Quantum.Solver.Search
import ShannonKEM.Quantum.Solver.Tuning
/-!
# The score of one selection

A selection that omits an error would ideally make the test accept with probability `α`, and its walks
only cost time. One that omits none has some ideal rate `α + Δ`, and scores about `Δ - τ` if that is
positive and not too large. On the solver's one instance the rates are a little off, and the bounds allow
for this.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Real Classical

/-- This is about `y` at first, and levels off at `1 / ρ`. -/
def saturate (ρ y : ℝ) : ℝ := y / (1 + ρ * y)

/-- What a rise by `Δ` is worth to walks with the threshold `τ`. -/
def gain (ρ τ Δ : ℝ) : ℝ := saturate ρ (max (Δ - τ) 0)

/-- A rise just below the threshold makes a walk last long, and may be worth nothing. -/
def Doubtful (τ Δ : ℝ) : Prop := 9 / 10 * τ < Δ ∧ Δ ≤ τ

section
variable {ρ y y' : ℝ} (ρ0 : 0 ≤ ρ) (y0 : 0 ≤ y)
include ρ0 y0

theorem saturate_nonneg : 0 ≤ saturate ρ y := by unfold saturate; positivity

theorem saturate_le_self : saturate ρ y ≤ y := div_le_self y0 (le_add_of_nonneg_right (by positivity))

/-- Saturation is monotone and concave. -/
theorem saturate_le {k m : ℝ} (y0' : 0 ≤ y') (k1 : 1 ≤ k) (m0 : 0 ≤ m) (h : y ≤ k * y' + m) :
    saturate ρ y ≤ k * saturate ρ y' + m := by
  have first := mul_nonneg ρ0 y0
  have second := mul_nonneg ρ0 y0'
  rw [saturate, saturate, ← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ (by linarith), sub_mul,
    div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_right k1 (mul_nonneg first y0'), mul_nonneg m0 first,
    mul_nonneg m0 second, mul_nonneg m0 (mul_nonneg first second)]

theorem saturate_mono (h : y ≤ y') : saturate ρ y ≤ saturate ρ y' := by
  linarith [saturate_le ρ0 y0 (y0.trans h) le_rfl le_rfl (by linarith)]

/-- Below `η / ρ`, it costs at most a factor `1 + η`. -/
theorem le_saturate {η : ℝ} (h : ρ * y ≤ η) : y / (1 + η) ≤ saturate ρ y :=
  div_le_div_of_nonneg_left y0 (by positivity) (by linarith)

end

theorem gain_nonneg {ρ : ℝ} (ρ0 : 0 ≤ ρ) (τ Δ : ℝ) : 0 ≤ gain ρ τ Δ :=
  saturate_nonneg ρ0 (le_max_right ..)

theorem gain_eq_zero {ρ τ Δ : ℝ} (h : Δ ≤ τ) : gain ρ τ Δ = 0 := by
  rw [gain, max_eq_right (by linarith), saturate, zero_div]

namespace Tuning
variable (T : Tuning) {r : ℝ} (useful : Prop)

/-- The rate `r` stands in for the ideal rate `α + Δ` with the relative error `x`. -/
structure Approximates (r Δ x : ℝ) : Prop where
  nonneg : 0 ≤ x
  null : Δ ≤ 0 → r ≤ T.α + (x + 2 * x ^ 2) * T.τ
  near : 0 < Δ → |r - (T.α + Δ)| ≤ (x + 2 * x ^ 2) * (T.τ + Δ)

variable (h0 : 0 ≤ r) (h1 : r ≤ 1)
include h0 h1

/-- A walk with drift at most `d` survives with probability, and costs time, in proportion. -/
theorem long_walk {d : ℝ} (d0 : 0 ≤ d) (h : r ≤ T.walk.balance + d) :
    T.walk.alive r T.length ≤ 2 * d + T.τ / 256 ∧
      T.price * T.walk.duration r T.length ≤ d / 1000 + 258 * T.toll := by
  have τ0 := T.τ_pos
  have ζ := T.variance_le (r := T.walk.balance) le_rfl (by linarith [T.balance.1])
    (by linarith [T.balance.2])
  obtain ⟨e, e0, ed, er, e1⟩ : ∃ e, 0 ≤ e ∧ e ≤ d ∧ r - T.walk.balance ≤ e ∧ e ≤ 1 - T.walk.balance :=
    ⟨max (r - T.walk.balance) 0, le_max_right .., max_le (by linarith) d0, le_max_left ..,
      max_le (by linarith) (sub_nonneg.2 T.walk.balance_le_one)⟩
  obtain ⟨alive, time⟩ := T.walk.long_walk h0 h1 (τ := T.τ / 256) (n := T.length) e0 (by linarith)
    (by linarith) (by linarith [mul_le_mul_of_nonneg_right T.length_mem.1 (sq_nonneg T.τ)])
    (by linarith [mul_le_mul_of_nonneg_right T.length_mem.1 τ0.le, T.one_le])
  have time : T.walk.duration r T.length ≤ T.K * (131074 * e + 258 * T.τ) := by
    linarith [mul_le_mul_of_nonneg_right T.length_mem.2 (show 0 ≤ 2 * e + T.τ / 256 by positivity),
      T.one_le]
  rw [toll]
  exact ⟨by linarith, by
    linarith [mul_le_mul_of_nonneg_left time T.price_pos.le, mul_le_mul_of_nonneg_right T.cheap.1 e0]⟩

theorem profit_ge : 999 / 1000 * T.walk.alive r T.length - 258 * T.toll ≤ T.profit T.price r := by
  have time := (T.long_walk h0 h1 (T.walk.alive_nonneg h0 h1 T.length)
    (by linarith [T.walk.drift_le_alive h0 h1 T.length])).2
  rw [Plan.profit]
  linarith

/-- The denominator of the score is hardly below 1, and grows with the chance of surviving. -/
theorem denominator_ge :
    99999 / 100000 + 999 / 1000 * (T.ρ * T.walk.alive r T.length) ≤ 1 + T.ρ * T.profit T.price r := by
  linarith [mul_le_mul_of_nonneg_left (T.profit_ge h0 h1) T.ρ_nonneg,
    show T.ρ * T.toll ≤ _ from T.cheap.2.1]

theorem denominator_pos : 0 < 1 + T.ρ * T.profit T.price r := by
  linarith [T.denominator_ge h0 h1, mul_nonneg T.ρ_nonneg (T.walk.alive_nonneg h0 h1 T.length)]

/-- At worst, a selection loses the `cost` of its runs and its chance of surviving. -/
theorem score_ge {cost : ℝ} (cost0 : 0 ≤ cost)
    (h : 999 / 1000 * T.walk.alive r T.length - cost ≤ T.profit T.price r) :
    -(10001 / 10000 * cost) - 106 / 100 * saturate T.ρ (T.walk.alive r T.length) ≤
      T.score T.price T.ρ r useful := by
  have alive := T.walk.alive_nonneg h0 h1 T.length
  have product := mul_nonneg T.ρ_nonneg alive
  have level := saturate_nonneg T.ρ_nonneg alive
  have cancel : saturate T.ρ (T.walk.alive r T.length) * (1 + T.ρ * T.walk.alive r T.length) = _ :=
    div_mul_cancel₀ _ (by linarith)
  rw [Plan.score, le_div_iff₀ (T.denominator_pos h0 h1)]
  split_ifs <;> linarith [mul_le_mul_of_nonneg_left (T.denominator_ge h0 h1) cost0,
    mul_le_mul_of_nonneg_left (T.denominator_ge h0 h1) level, mul_nonneg cost0 product]

/-- A walk with the drift `-c τ` loses about `toll / 2 c`. -/
theorem score_of_falling {c : ℝ} (c0 : 95 / 1000 ≤ c) (c1 : c ≤ 997 / 1000)
    (h : r ≤ T.walk.balance - c * T.τ) :
    -((10001 / 10000 * (1 / (2 * c)) + 1 / 100000) * T.toll) ≤ T.score T.price T.ρ r useful := by
  have τ0 := T.τ_pos
  have K0 := T.K_pos
  have toll := T.toll_pos
  have pos : 0 < c := by linarith
  have low := mul_le_mul_of_nonneg_right c0 τ0.le
  have ζ := T.variance_le (r := T.walk.balance) (mul_pos pos τ0).le
    (by linarith [T.balance.1, mul_le_mul_of_nonneg_right c1 τ0.le]) (by linarith [T.balance.2])
  have time : T.walk.duration r T.length ≤ 1 / (2 * c) * T.τ * T.K := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * (c * T.τ) by positivity)
    rw [show 2 * (c * T.τ) * (1 / (2 * c) * T.τ * T.K) = T.K * T.τ ^ 2 by field_simp]
    exact (T.walk.duration_le h0 h1 (mul_pos pos τ0) h T.length).trans ζ
  have long : 295 ≤ T.length * ((95 / 1000 * T.τ) ^ 2 / (2 * (T.K * T.τ ^ 2))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right T.length_mem.1 (sq_nonneg T.τ), mul_nonneg K0.le (sq_nonneg T.τ)]
  have alive0 := T.walk.alive_nonneg h0 h1 T.length
  have alive : T.walk.alive r T.length ≤ T.toll * (1 / 2) ^ 20 :=
    calc _ ≤ _ := T.walk.alive_le_exp (s := 95 / 1000 * T.τ) (ζ := T.K * T.τ ^ 2) h0 (by positivity)
            (by linarith) (by linarith) _
      _ ≤ (1 / 2) ^ (400 + 20) := exp_le_half_pow _ (by push_cast; linarith)
      _ ≤ _ := (pow_add _ _ _).trans_le (mul_le_mul_of_nonneg_right T.dear (by positivity))
  linarith [saturate_le_self T.ρ_nonneg alive0,
    T.score_ge useful h0 h1 (cost := 1 / (2 * c) * T.toll) (by positivity) (by
      rw [Plan.profit, Tuning.toll]
      linarith [mul_le_mul_of_nonneg_left time T.price_pos.le])]

/-- A selection that does not raise the rate, such as one that omits an error. -/
theorem score_null {Δ x : ℝ} (h : T.Approximates r Δ x) (null : Δ ≤ 0) :
    -(5021 / 10000 * T.toll) - 5 * T.τ * x ^ 2 ≤ T.score T.price T.ρ r useful := by
  obtain ⟨x0, le, -⟩ := h
  replace le := le null
  have τ0 := T.τ_pos
  have balance := T.balance.1
  have toll := T.toll_pos
  have cheap := T.toll_le
  have scaled {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h τ0.le
  rcases le_total x (1 / 1024) with small | small
  · linarith [scaled (sq_nonneg x), T.score_of_falling useful h0 h1 (c := 996 / 1000) (by norm_num)
      (by norm_num) (by linarith [scaled small, scaled (pow_le_pow_left₀ x0 small 2)])]
  rcases le_total x (46 / 100) with large | large
  · linarith [scaled (pow_le_pow_left₀ (by norm_num) small 2), T.score_of_falling useful h0 h1 le_rfl
      (by norm_num) (by linarith [scaled large, scaled (pow_le_pow_left₀ x0 large 2)])]
  · have alive := (T.long_walk h0 h1 (d := 226 / 100 * x ^ 2 * T.τ) (by positivity)
      (by linarith [scaled (sq_nonneg (x - 25 / 13))])).1
    linarith [T.score_ge useful h0 h1 (by positivity) (T.profit_ge h0 h1),
      saturate_le_self T.ρ_nonneg (T.walk.alive_nonneg h0 h1 T.length),
      scaled (pow_le_pow_left₀ (by norm_num) large 2)]

/-- A selection that raises the rate. The number `y` bounds the errors of all its rates. -/
theorem score_of_rise {Δ x y : ℝ} (h : T.Approximates r Δ x) (rise : 0 < Δ) (xy : 2 ^ 20 * x ^ 2 ≤ y)
    (decodes : y ≤ 1 → 9 / 10 * T.τ ≤ Δ → useful) :
    998 / 1000 * gain T.ρ T.τ Δ - T.toll * (5272 / 1000 + 254 * if Doubtful T.τ Δ then 1 else 0) -
      (T.τ / 64 + 4 * gain T.ρ T.τ Δ) * y ≤ T.score T.price T.ρ r useful := by
  have x0 := h.nonneg
  obtain ⟨ge, le⟩ := abs_le.1 (h.near rise)
  have τ0 := T.τ_pos
  obtain ⟨low, high⟩ := T.balance
  have toll := T.toll_pos
  have cheap := T.toll_le
  have y0 : 0 ≤ y := le_trans (by positivity) xy
  have g0 := gain_nonneg T.ρ_nonneg T.τ Δ
  have doubt : 0 ≤ T.toll * if Doubtful T.τ Δ then 1 else 0 := by split_ifs <;> linarith
  have alive := T.walk.alive_nonneg h0 h1 T.length
  have profit := T.profit_ge h0 h1
  have scaled {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h (add_pos τ0 rise).le
  rcases le_total y 1 with typical | atypical
  · have error := scaled (show x + 2 * x ^ 2 ≤ 1 / 1000 by linarith [sq_nonneg (x - 1 / 1024)])
    have spare : 0 ≤ (T.τ / 64 + 4 * gain T.ρ T.τ Δ) * y := by positivity
    rcases le_or_gt Δ (9 / 10 * T.τ) with weak | strong
    · linarith [gain_eq_zero (ρ := T.ρ) (show Δ ≤ T.τ by linarith),
        T.score_of_falling useful h0 h1 le_rfl (by norm_num) (by linarith)]
    rw [Plan.score, ite_eq_left (decodes typical strong.le), sub_zero]
    rcases le_or_gt Δ T.τ with below | above
    · have : -(259 * T.toll) ≤ T.profit T.price r / (1 + T.ρ * T.profit T.price r) := by
        rw [le_div_iff₀ (T.denominator_pos h0 h1)]
        linarith [mul_le_mul_of_nonneg_left (T.denominator_ge h0 h1) toll.le,
          mul_nonneg toll.le (mul_nonneg T.ρ_nonneg alive)]
      rw [ite_eq_left ⟨strong, below⟩]
      linarith [gain_eq_zero (ρ := T.ρ) below]
    · have drift := T.walk.drift_le_alive h0 h1 T.length
      have : gain T.ρ T.τ Δ ≤ 1000 / 998 * (T.profit T.price r / (1 + T.ρ * T.profit T.price r)) + 0 :=
        saturate_le T.ρ_nonneg (le_max_right ..) (by linarith) (by norm_num) le_rfl
          (max_le (by linarith) (by linarith))
      linarith
  · have error := scaled (show x + 2 * x ^ 2 ≤ y / 1000 by linarith [sq_nonneg (x - 1 / 1024)])
    obtain ⟨g, hg⟩ : ∃ g, max (Δ - T.τ) 0 = g := ⟨_, rfl⟩
    obtain ⟨g1, g2⟩ := max_le_iff.1 hg.le
    have yτ := mul_le_mul_of_nonneg_right atypical τ0.le
    have survives := (T.long_walk h0 h1 (d := y * (1001 / 1000 * g + T.τ / 200)) (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left g1 y0, mul_le_mul_of_nonneg_right atypical g2])).1
    have level := saturate_le (k := 201 / 100 * y) (m := 14 / 1000 * y * T.τ) T.ρ_nonneg alive g2
      (by linarith) (by positivity) (by linarith [mul_nonneg y0 g2])
    rw [← hg, ← gain] at level
    linarith [T.score_ge useful h0 h1 (by positivity) profit, mul_le_mul_of_nonneg_right atypical g0]

end Tuning
end ShannonKEM.KEM.Solver
