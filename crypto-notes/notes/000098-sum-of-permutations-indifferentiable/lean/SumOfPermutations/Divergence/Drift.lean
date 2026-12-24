import SumOfPermutations.Divergence.Rates
import SumOfPermutations.Real.Step

/-!
# The unseen values drift together in the two worlds (Proposition 12.5, Steps 1 to 3)

Losing a race makes a color less likely. In the ideal world `ln w̃(z)` falls by `τ λ(z)`. In the real world `ln w(z)`
falls, on average, by the probability that an input of color `z` would have been the answer. These nearly agree by Lemma
12.3, so `ln (w / w̃)` changes by little more than a fluctuation of mean zero.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open scoped BigOperators
open Real (exp log)

/-- If a random function `Y'` is `Y`, plus noise `B` of mean zero, plus a drift of norm at most `a`, plus a constant,
then the noise adds only its mean square to the variance. -/
theorem ex_variance_le {Ω Z : Type} {μ : Law Ω} {ν : Law Z} {Y : Z → ℝ} {Y' : Ω → Z → ℝ} (B : Ω → Z → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (fair : ∀ z, μ.ex (B · z) = 0) (noise : (ν.ex fun z => μ.ex fun ω => B ω z ^ 2) ≤ b)
    (drift : ∀ ω ∈ μ.support, ∃ c, rms ν (fun z => Y' ω z - Y z - B ω z - c) ≤ a) :
    (μ.ex fun ω => ν.variance (Y' ω)) ≤ (√(ν.variance Y + b) + a) ^ 2 := by
  let R (ω : Ω) := rms ν fun z => Y z - ν.ex Y + B ω z
  have orthogonal : rms μ R ≤ √(ν.variance Y + b) := Real.sqrt_le_sqrt <| by
    simp only [R, rms_sq, μ.ex_comm ν, add_sq, Law.ex_add, Law.ex_const, Law.ex_const_mul, fair, mul_zero, add_zero]
    exact add_le_add le_rfl noise
  calc _ ≤ rms μ (fun ω => R ω + a) ^ 2 := by
        rw [rms_sq]
        refine μ.ex_mono_support fun ω hω => ?_
        obtain ⟨c, small⟩ := drift ω hω
        refine (ν.variance_le_ex_sub_sq _ (ν.ex Y + c)).trans ?_
        rw [← rms_sq]
        exact pow_le_pow_left₀ (rms_nonneg _ _) (le_of_eq_of_le (congrArg _ (funext fun z => by ring))
          ((rms_add_le _ _ _).trans (add_le_add (le_refl (R ω)) small))) 2
    _ ≤ _ := pow_le_pow_left₀ (rms_nonneg _ _)
        ((rms_add_le _ _ _).trans (add_le_add orthogonal (by rw [rms_const, abs_of_nonneg ha]))) 2

variable {Γ : Graph} {P : Params Γ}

namespace View
variable {s : View Γ} {π : Matching Γ}

/-- The relative change of `w` in one query. -/
def J (s : View Γ) (c : Query Γ) (π : Matching Γ) (z : Γ.Z) : ℝ := ((s.after π c).w z - s.w z) / s.w z

/-- `λ*(z)`: the real-world probability that the query is about the fresh input `x`, given that its color is `z`. -/
def realRate (s : View Γ) (c : Query Γ) (x : Γ.X) (z : Γ.Z) : ℝ :=
  (s.posterior.pr fun π => π.subject c = x ∧ π.color x = z) / s.w z

namespace Early
variable (hs : s.Early P)
include hs

/-- The rates are nearly constant, except at the few colors that lead to a used vertex. -/
theorem exists_typical_rate (c : Query Γ) : ∃ typical, 𝔼 z, (s.rate c z - typical) ^ 2 ≤ 2 * P.σ / Γ.L ^ 2 := by
  have σ := P.σ_pos
  obtain _ | _ | y := c
  iterate 2 exact ⟨0, by simp only [rate, sub_self, Fintype.expect_const]; norm_num; positivity⟩
  refine ⟨s.β y / Γ.L, ?_⟩
  have pointwise (z : Γ.Z) :
      (s.table.α (Γ.mate y z) * s.table.h z - 1) ^ 2 ≤ (if Γ.mate y z ∈ s.table.used then 1 else 0) + P.σ / 2 := by
    split_ifs with used
    · rw [hs.weights.α_used _ used]
      linarith
    have near : |s.table.α (Γ.mate y z) * (s.table.h z - 1) + (s.table.α (Γ.mate y z) - 1)| ≤ 8 * P.σ := by
      obtain ⟨α₀, α₁, -⟩ := hs.vertex_bounds (Γ.mate y z)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg α₀]
      linarith [mul_le_mul α₁ (hs.weights.h_near z) (abs_nonneg _) (by norm_num), hs.weights.α_near _ used, hs.θ_le]
    have square := pow_le_pow_left₀ (abs_nonneg _) near 2
    rw [sq_abs] at square
    linarith [mul_le_mul_of_nonneg_left P.σ_le σ.le]
  have mean := expect_le_expect (s := univ) fun z _ => pointwise z
  rw [expect_add_distrib, Fintype.expect_const, ← pr_unif_eq_expect] at mean
  obtain ⟨-, -, β₀, β₁⟩ := hs.vertex_bounds y
  calc _ = s.β y ^ 2 * (𝔼 z, (s.table.α (Γ.mate y z) * s.table.h z - 1) ^ 2) / Γ.L ^ 2 := by
        rw [mul_expect, expect_div]
        exact expect_congr rfl fun z _ => by rw [rate]; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((mul_le_mul (pow_le_pow_left₀ β₀ β₁ 2) mean (expect_nonneg fun _ _ => sq_nonneg _)
        (sq_nonneg _)).trans (by linarith [hs.pr_used_neighbor_le y])) (sq_nonneg _)

/-- Lemma 12.3 for a fresh input that the query does not name. -/
theorem exists_bystander (free : s.CollisionFree P.μ) (c : Query Γ) :
    ∃ x ∈ s.fresh, s.posterior.pr (·.subject c = x) ≤ 1.1 / Γ.L ∧
      ‖fun z => s.rate c z - s.realRate c x z‖₂ ≤ (1.6 * s.ε + 1.05 * P.δ) / Γ.L := by
  have L := Γ.L_pos
  have δ := P.δ_pos
  have ε : 0 ≤ s.ε := rms_nonneg _ _
  have many : 1 < s.fresh.card := by
    have : (s.size : ℝ) < P.q := Nat.cast_lt.2 hs.size_lt
    exact Nat.one_lt_cast.1 (by linarith [hs.card_fresh, P.q_le, Γ.L_ge P.n_ge] : (1 : ℝ) < s.fresh.card)
  have named (x₀ : Γ.X) (subject : ∀ π : Matching Γ, π.subject c = x₀) (still : ∀ z, s.rate c z = 0) :
      ∃ x ∈ s.fresh, s.posterior.pr (·.subject c = x) ≤ 1.1 / Γ.L ∧
        ‖fun z => s.rate c z - s.realRate c x z‖₂ ≤ (1.6 * s.ε + 1.05 * P.δ) / Γ.L := by
    obtain ⟨x, hx, other⟩ := exists_mem_ne many x₀
    refine ⟨x, hx, ?_⟩
    simp only [realRate, subject, still, other.symm, false_and, Law.pr_false, zero_div, sub_self, rms_const, abs_zero]
    constructor <;> positivity
  obtain x | x | y := c
  · exact named x (fun _ => rfl) fun _ => rfl
  · exact named x (fun π => (Matching.answer_eq_iff.1 (rfl : π.answer (.forward x) = _)).1) fun _ => rfl
  obtain ⟨x, hx⟩ := card_pos.1 (zero_lt_one.trans many)
  have outside : x ∉ s.table.inputs := (mem_fresh.1 hx).1
  refine ⟨x, hx, ?_, ?_⟩
  · calc _ = ∑ z, s.winProb y x z :=
          (Law.pr_eq_sum_fiber _ _ (·.color x)).trans (sum_congr rfl fun z _ => Law.pr_congr _ fun _ => and_comm)
      _ ≤ _ := (sum_le_sum fun z _ => hs.winProb_le free outside y z).trans_eq
          (by simp only [hs.colorProb_fresh hx, ← sum_mul, hs.sum_w, one_mul])
  have small : ‖s.Δ y‖₂ ≤ 1.6 * s.ε := rms_unif_le (by positivity) <| le_of_mul_le_mul_left
    ((Γ.sum_Z _).ge.trans ((hs.sum_Δ_sq_le y).trans (mul_le_mul_of_nonneg_right Γ.L_le_d (sq_nonneg _)))) Γ.d_pos
  calc _ ≤ 1 / Γ.L * ‖s.Δ y‖₂ + 1.05 * P.δ / Γ.L := rms_le_mul_add (by positivity) (by positivity) fun z _ => by
        have near := hs.rates_near free outside y z
        rw [hs.colorProb_fresh hx, mul_comm] at near
        have w := hs.zero_lt_w z
        rw [realRate, ← mul_div_cancel_right₀ (s.rate _ z) w.ne', ← sub_div, abs_div, abs_of_pos w, div_le_iff₀ w]
        exact near.trans_eq (by ring)
    _ ≤ 1 / Γ.L * (1.6 * s.ε) + 1.05 * P.δ / Γ.L := by gcongr
    _ = _ := by ring

variable (room : s.size + 1 < P.q)
include room

/-- Step 1: the relative change is small. -/
theorem J_small (fits : s.Fits π) (c : Query Γ) :
    (∀ z, |s.J c π z| ≤ 5.4 / Γ.L) ∧ 𝔼 z, s.J c π z ^ 2 ≤ 58 * P.σ / Γ.L ^ 2 := by
  have L := inv_pos.2 Γ.L_pos
  have σ := P.σ_pos
  have relative (z : Γ.Z) : |s.J c π z| ≤ 1.01 * |Γ.d * ((s.after π c).w z - s.w z)| := by
    have pos := mul_pos Γ.d_pos (hs.zero_lt_w z)
    rw [J, ← mul_div_mul_left _ _ Γ.d_pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos]
    have nonneg := abs_nonneg (Γ.d * ((s.after π c).w z - s.w z))
    linarith [mul_le_mul_of_nonneg_left (hs.density_bounds z).1 nonneg]
  have largest (z : Γ.Z) : |s.J c π z| ≤ 5.4 / Γ.L := by
    have step := hs.abs_w_step_le room fits c z
    rw [div_eq_mul_inv] at step ⊢
    linarith [relative z]
  refine ⟨largest, ?_⟩
  calc _ ≤ 𝔼 z, 5.4 / Γ.L * (1.01 * |Γ.d * ((s.after π c).w z - s.w z)|) := expect_le_expect fun z _ => by
        rw [← sq_abs, sq]
        exact mul_le_mul (largest z) (relative z) (abs_nonneg _) ((abs_nonneg _).trans (largest z))
    _ ≤ _ := by
        have step := mul_le_mul_of_nonneg_left (hs.expect_w_step_le room fits c) L.le
        simp only [← mul_expect, div_eq_mul_inv, ← inv_pow] at step ⊢
        linarith [mul_pos σ (pow_pos L 2)]

/-- Step 2: the color of a fresh input `x` has a distribution that is a martingale. So if `x` stays fresh, `z` loses
`λ*(z)`. -/
theorem ex_J_near (c : Query Γ) {x : Γ.X} (hx : x ∈ s.fresh) (z : Γ.Z) :
    |s.posterior.ex (s.J c · z) + s.realRate c x z - s.posterior.pr (·.subject c = x)| ≤
      s.posterior.pr (·.subject c = x) * (5.4 / Γ.L) := by
  have w := (hs.zero_lt_w z).ne'
  have martingale : (s.posterior.ex fun π => (s.after π c).colorProb x z) = s.w z :=
    (hs.ex_after c fun _ => _).trans (hs.colorProb_fresh hx z)
  have pointwise (π : Matching Γ) (hπ : π ∈ s.posterior.support) :
      s.J c π z + (if π.subject c = x ∧ π.color x = z then 1 else 0) / s.w z - (if π.subject c = x then 1 else 0) =
        (if π.subject c = x then 1 else 0) * s.J c π z + ((s.after π c).colorProb x z / s.w z - 1) := by
    have fits := hs.mem_support.1 hπ
    by_cases touched : π.subject c = x
    · rw [(fits.after c).colorProb_eq (by simp [fresh_after, touched])]
      simp [touched, add_sub_assoc]
    · have early : (s.after π c).Early P := ⟨hs.toValid.after fits c, (s.size_after_le π c).trans_lt room⟩
      rw [early.colorProb_fresh (by simp [fresh_after, hx, Ne.symm touched])]
      simp [touched, J, sub_div, w]
  have mean := s.posterior.ex_congr_support pointwise
  simp only [Law.ex_sub, Law.ex_add, Law.ex_div_const, ← Law.pr_eq, Law.ex_const, martingale, div_self w, sub_self,
    add_zero] at mean
  rw [realRate, mean, Law.pr_eq, ← Law.ex_mul_const]
  refine (Law.abs_ex_le _ _).trans (Law.ex_mono_support _ fun π hπ => ?_)
  split_ifs <;> simp [(hs.J_small room (hs.mem_support.1 hπ) c).1 z]

/-- Step 3, the drift `H`. -/
theorem drift_le (free : s.CollisionFree P.μ) (fits : s.Fits π) (c : Query Γ) :
    ∃ shift, ‖fun z => log (1 + s.J c π z) - s.J c π z + s.posterior.ex (s.J c · z) + s.rate c z - shift‖₂ ≤
      (1.6 * s.ε + 2 * P.δ) / Γ.L := by
  have L := inv_pos.2 Γ.L_pos
  have δ := P.δ_pos
  obtain ⟨x, hx, rare, near⟩ := hs.exists_bystander free c
  refine ⟨s.posterior.pr (·.subject c = x), (rms_le_mul_add (g := fun z => s.rate c z - s.realRate c x z) zero_le_one
    (c := 0.95 * P.δ * Γ.L⁻¹) (by positivity) fun z _ => ?_).trans ?_⟩
  · have small := (hs.J_small room fits c).1 z
    have mean := abs_le.1 (hs.ex_J_near room c hx z)
    have δ_ge := P.δ_ge
    simp only [div_eq_mul_inv] at small mean rare δ_ge
    have above : -(1 / 6) ≤ s.J c π z := by linarith [(abs_le.1 small).1, P.δ_le]
    have square := pow_le_pow_left₀ (abs_nonneg _) small 2
    rw [sq_abs] at square
    rw [abs_le]
    constructor <;> linarith [mean.1, mean.2, sub_log_le above, Real.log_one_add_le (x := s.J c π z) (by linarith),
      le_abs_self (s.rate c z - s.realRate c x z), neg_abs_le (s.rate c z - s.realRate c x z), sq_nonneg Γ.L⁻¹,
      mul_le_mul_of_nonneg_left rare L.le, mul_le_mul_of_nonneg_left δ_ge L.le]
  · rw [div_eq_mul_inv] at near ⊢
    linarith

/-- Step 3, the fluctuation `B`. Its two terms are independent. -/
theorem fluctuation_le (c : Query Γ) : ∃ typical,
    (𝔼 z, s.posterior.ex fun π => Γ.clock.ex fun τ =>
      (s.J c π z - s.posterior.ex (s.J c · z) + (s.rate c z - typical) * (τ - 1)) ^ 2) ≤ 64 * P.σ / Γ.L ^ 2 := by
  obtain ⟨typical, rates⟩ := hs.exists_typical_rate c
  have time (a b : ℝ) : (Γ.clock.ex fun τ => (a + b * (τ - 1)) ^ 2) ≤ a ^ 2 + b ^ 2 := by
    rw [Γ.clock.ex_congr (ψ := fun τ => (a - b) ^ 2 + τ * (2 * (a - b) * b) + τ ^ 2 * b ^ 2) fun τ => by ring, Law.ex_add,
      Law.ex_add, Law.ex_const, Law.ex_mul_const, Law.ex_mul_const, Γ.isClock.mean]
    linarith [mul_le_mul_of_nonneg_right Γ.isClock.sq_le (sq_nonneg b)]
  refine ⟨typical, ?_⟩
  calc _ ≤ 𝔼 z, ((s.posterior.ex fun π => s.J c π z ^ 2) + (s.rate c z - typical) ^ 2) := expect_le_expect fun z _ => by
        refine (Law.ex_mono _ fun π => time _ _).trans ?_
        rw [Law.ex_add, Law.ex_const]
        exact add_le_add (s.posterior.variance_le_ex_sq (s.J c · z)) le_rfl
    _ ≤ 58 * P.σ / Γ.L ^ 2 + 2 * P.σ / Γ.L ^ 2 := by
        rw [expect_add_distrib, ← ex_expect]
        exact add_le_add (Law.ex_le_const_support _ fun π hπ => (hs.J_small room (hs.mem_support.1 hπ) c).2) rates
    _ ≤ _ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith [P.σ_pos]) (sq_nonneg _)

end Early
end View

namespace Timed

/-- The standard deviation of `Y = ln (w / w̃)` at a uniform color: its norm, up to an additive constant. -/
def spread (s : Timed Γ) : ℝ := √((unif Γ.Z).variance fun z => log (s.view.w z) + s.exposure z)

variable {s : Timed Γ} {P : Params Γ}

theorem spread_empty (P : Params Γ) : (empty : Timed Γ).spread = 0 := by
  simp only [spread, empty, View.w_empty P, Law.variance_const, Real.sqrt_zero]

/-- `κ²` is the variance of `exp (-Y)` under `w`, and `exp (-Y) ≤ 1.03`. -/
theorem Early.κ_le (hs : s.Early P) (good : s.Good P) : s.κ ≤ 1.04 * s.spread := by
  have w := hs.view.zero_lt_w
  let real : Law Γ.Z := .ofMass s.view.w (fun z => (w z).le) hs.view.sum_w
  let Y (z : Γ.Z) := log (s.view.w z) + s.exposure z + log (∑ z, exp (-s.exposure z))
  have ratio (z : Γ.Z) : exp (-Y z) = s.unseen.mass z / s.view.w z := by
    rw [unseen, Law.mass_ofMass, Real.exp_neg (Y z), Real.exp_add, Real.exp_add, Real.exp_log (w z),
      Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty), Real.exp_neg (s.exposure z), mul_inv, mul_inv]
    ring
  have bounded (z : Γ.Z) : exp (-Y z) ≤ 1.03 := by linarith [ratio z, (abs_le.1 (hs.ratio_near good z)).2]
  have lipschitz {a b : ℝ} (ha : exp (-a) ≤ 1.03) : exp (-a) - exp (-b) ≤ 1.03 * |a - b| :=
    (Real.exp_sub_exp_le _ _).trans ((mul_le_mul (by linarith [neg_abs_le (a - b)]) ha (Real.exp_pos _).le
      (abs_nonneg (a - b))).trans_eq (mul_comm _ _))
  obtain ⟨z₀, below⟩ := (unif Γ.Z).exists_le_ex Y
  have close (z : Γ.Z) : |exp (-Y z) - exp (-(unif _).ex Y)| ≤ 1.03 * |Y z - (unif _).ex Y| :=
    abs_sub_le_iff.2 ⟨lipschitz (bounded z),
      abs_sub_comm (Y z) _ ▸ lipschitz ((Real.exp_le_exp.2 (neg_le_neg below)).trans (bounded z₀))⟩
  rw [κ, spread, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.04), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc _ = real.variance fun z => exp (-Y z) := by
        simp only [Law.variance, real, Law.ex_ofMass, ratio, mul_div_cancel₀ _ (w _).ne', Law.sum_mass]
        exact sum_congr rfl fun z _ => by have := w z; field_simp
    _ ≤ real.ex fun z => (exp (-Y z) - exp (-(unif _).ex Y)) ^ 2 := Law.variance_le_ex_sub_sq _ _ _
    _ ≤ 1.04 ^ 2 * (unif _).variance Y := by
        rw [Law.ex_ofMass, Γ.sum_Z, ← ex_unif_eq_expect, Law.variance, ← Law.ex_const_mul, ← Law.ex_const_mul]
        refine Law.ex_mono _ fun z => ?_
        have square := pow_le_pow_left₀ (abs_nonneg _) (close z) 2
        rw [mul_pow, sq_abs, sq_abs] at square
        linarith [mul_le_mul (hs.view.density_bounds z).2 square (sq_nonneg _) (by norm_num), sq_nonneg (Y z - (unif _).ex Y)]
    _ = _ := congrArg _ (Law.variance_add_const _ _ _)

/-- A query adds to `Y` a fluctuation of mean zero and variance `64 σ / L²`, and a drift of norm `(1.6 ε + 2 δ) / L`. -/
theorem Early.spread_step (hs : s.Early P) (good : s.Good P) (room : s.view.size + 1 < P.q) (c : Query Γ) :
    (s.view.posterior.ex fun π => Γ.clock.ex fun τ => (s.after c π τ).spread ^ 2) ≤
      (√(s.spread ^ 2 + 64 * P.σ / Γ.L ^ 2) + (1.6 * s.view.ε + 2 * P.δ) / Γ.L) ^ 2 := by
  obtain ⟨typical, noise⟩ := hs.view.fluctuation_le room c
  simp only [spread, Real.sq_sqrt (Law.variance_nonneg _ _)]
  refine ex_variance_le (μ := s.view.posterior.prod Γ.clock)
    (Y' := fun ω z => log ((s.view.after ω.1 c).w z) + (s.exposure z + ω.2 * s.view.rate c z))
    (fun ω z => s.view.J c ω.1 z - s.view.posterior.ex (s.view.J c · z) + (s.view.rate c z - typical) * (ω.2 - 1))
    (div_nonneg (by linarith [show 0 ≤ s.view.ε from rms_nonneg _ _, P.δ_pos]) Γ.L_pos.le) (fun z => ?_)
    ((ex_unif_eq_expect _).trans_le noise) ?_
  · simp only [Law.ex_prod, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Γ.isClock.mean, sub_self, mul_zero, add_zero]
  rintro ⟨π, τ⟩ possible
  have fits := hs.view.mem_support.1 (Law.mem_support_prod.1 possible).1
  have early : (s.view.after π c).Early P := ⟨hs.view.toValid.after fits c, (s.view.size_after_le π c).trans_lt room⟩
  obtain ⟨shift, drift⟩ := hs.view.drift_le room good.1 fits c
  refine ⟨shift + typical * (τ - 1), le_of_eq_of_le (congrArg _ (funext fun z => ?_)) drift⟩
  have w := (hs.view.zero_lt_w z).ne'
  rw [show 1 + s.view.J c π z = (s.view.after π c).w z / s.view.w z by rw [View.J]; field_simp; ring,
    Real.log_div (early.zero_lt_w z).ne' w]
  ring

end Timed

end SumOfPermutations
