import Forrelation.Pairs
import Forrelation.Score.TwoBits
import Shared.LinearAlgebra.Estimates

/-!
# Part I: every polynomial has a small level-two sum, approximately (Proposition 5.2)

The function `Ψ` is the smoothed score, averaged over parameters with `α = Θ(1)` and `1 - q = Θ(1 / D)`.

* It is within `3 d / D` of the probability of accepting, because the surplus is small (`Surplus`).
* The effect of a pair on it is `O(D)` times the loss for that pair (`TwoBits`).
* The loss is at most `κ + σ + τ` in absolute value, and these dimensions have a total of `O(D³)` (`Pairs`).
-/

noncomputable section
namespace Forrelation
open Finset Real
open Complexity (Restriction)

variable {K ι : Type} [Field K] {P : (ι → Bool) → K} {d D : ℕ}

namespace Score

/-! ## The range of the parameters -/

/-- `x` and `y` are about `-1 / D`, and `z` is about `-4`. -/
def box (pos : 1 ≤ D) : Box where
  center := ![-(1 / D), -(1 / D), -4]
  radius := ![1 / D / 2, 1 / D / 2, 1]
  radius_pos k := by fin_cases k <;> simp <;> positivity

private theorem step_mem (pos : 1 ≤ D) : 0 < (1 / D : ℝ) ∧ (1 / D : ℝ) ≤ 1 :=
  ⟨by positivity, div_le_one_of_le₀ (Nat.one_le_cast.2 pos) D.cast_nonneg⟩

/-- What we need to know of a point of the box. -/
structure InRange (D : ℕ) (t : Params) : Prop where
  le_q : exp (-(3 * (1 / D))) ≤ t.q
  q_le : t.q ≤ exp (-(1 / D))
  le_α : exp (-5) ≤ t.α
  α_le : t.α ≤ 1 / 2

theorem inRange {pos : 1 ≤ D} {t : Params} (mem : t ∈ box pos) : InRange D t := by
  obtain ⟨_, _⟩ := step_mem pos
  obtain ⟨_, _⟩ := abs_le.1 (show |t 0 - -(1 / D)| ≤ 1 / D / 2 from mem 0)
  obtain ⟨_, _⟩ := abs_le.1 (show |t 1 - -(1 / D)| ≤ 1 / D / 2 from mem 1)
  obtain ⟨_, _⟩ := abs_le.1 (show |t 2 - -4| ≤ 1 from mem 2)
  refine ⟨exp_le_exp.2 (by linarith), exp_le_exp.2 (by linarith), exp_le_exp.2 (by linarith), ?_⟩
  exact (exp_le_exp.2 (by linarith)).trans ((exp_neg_le_one_sub_half zero_le_one le_rfl).trans (by norm_num))

theorem InRange.gap {t : Params} (h : InRange D t) (pos : 1 ≤ D) : 1 - t.q ∈ Set.Icc (1 / D / 2 : ℝ) (3 * (1 / D)) :=
  ⟨by linarith [h.q_le, exp_neg_le_one_sub_half (step_mem pos).1.le (step_mem pos).2],
    by linarith [h.le_q, add_one_le_exp (-(3 * (1 / D : ℝ)))]⟩

theorem InRange.q_lt {t : Params} (h : InRange D t) (pos : 1 ≤ D) : t.q < 1 := by
  linarith [(h.gap pos).1, (step_mem pos).1]

/-- The sums and averages for the restriction `ρ` and the base point `b`. -/
def averaging [Fintype ι] (pos : 1 ≤ D) (ρ : Restriction ι) (b : ι → Bool) : Averaging ι where
  toProfile := scoreProfile ρ b
  D := D
  N := Fintype.card ι
  box := box pos
  qMax := exp (-(1 / D))
  weight_pos _ := le_rfl
  q_le _ mem := (inRange mem).q_le
  factor_nonneg t mem i s := by
    have small : exp (t 2 - t 1) ≤ 1 / 2 := (inRange mem).α_le
    have large : (2⁻¹ : ℝ) ≤ 2⁻¹ / t.q := le_div_self (by norm_num) t.q_pos ((inRange mem).q_lt pos).le
    have := t.q_pos
    have := exp_pos (t 2 - t 1)
    rcases state : ρ i with _ | _ | _ <;> rcases s with _ | _ | _ <;> cases base : b i <;>
      simp [Profile.factor, Profile.α, scoreProfile, state, base] <;> linarith

/-! ## The total loss -/

private theorem sum_pow_le (pos : 1 ≤ D) (s : Finset ℕ) : ∑ k ∈ s, exp (-(1 / D)) ^ k ≤ 2 * D := by
  obtain ⟨step_pos, step_le⟩ := step_mem pos
  have ratio := exp_neg_le_one_sub_half step_pos.le step_le
  calc _ ≤ (1 - exp (-(1 / D)))⁻¹ :=
        sum_le_hasSum s (fun _ _ => by positivity) (hasSum_geometric_of_lt_one (exp_pos _).le (by linarith))
    _ ≤ (1 / D / 2 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = _ := by simp

private theorem sum_sq_mul_pow_le (pos : 1 ≤ D) (s : Finset ℕ) : ∑ k ∈ s, (k : ℝ) ^ 2 * exp (-(1 / D)) ^ k ≤ 64 * D ^ 3 := by
  have term (k : ℕ) : (k : ℝ) ^ 2 * exp (-(1 / D)) ^ k ≤ (4 * D) ^ 2 * exp (-(1 / (2 * D : ℕ))) ^ k :=
    calc _ ≤ (4 * D * exp (k / (4 * D))) ^ 2 * exp (-(1 / D)) ^ k := by
          gcongr
          exact (div_le_iff₀' (by positivity)).1 (by linarith [add_one_le_exp (k / (4 * D) : ℝ)])
      _ = _ := by
          rw [mul_pow, mul_assoc]
          simp only [← exp_nat_mul, ← exp_add]
          push_cast
          ring_nf
  refine (sum_le_sum fun k _ => term k).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_pow_le (by omega) s) (sq_nonneg _)).trans_eq (by push_cast; ring)

variable [Fintype ι] [DecidableEq ι]

theorem banded (hP : HasCubeDegreeLE P D) {r N : ℕ} (lt : r < N) :
    Banded (fun _ => 1) (r + D) (range (N + D)) (columnsUpTo P r) where
  triangular _ _ ne := (multiplication_band hP (block_ne_zero.1 ne).2.2).1
  row_le _ _ ne := by
    obtain ⟨-, column, ne⟩ := block_ne_zero.1 ne
    exact (card_eq_sum_ones _).ge.trans ((multiplication_band hP ne).2.trans (Nat.add_le_add_right column D))
  depth_mem _ _ _ := mem_range.2 (by omega)

/-- The sum of `κ + σ + τ` over all pairs, which bounds the sum of the absolute losses. -/
def dimensions (P : (ι → Bool) → K) (r : ℕ) : Quantity ι := fun S =>
  ∑ i, ∑ j, (kappa (columnsUpTo P r) i j S + sigma (columnsUpTo P r) i j S + tau (columnsUpTo P r) i j S)

/-- The right side of (5.1) has mean `O(D³)`. -/
theorem mean_dimensions_le [Infinite K] (hP : HasCubeDegreeLE P D) (pos : 1 ≤ D) (ρ : Restriction ι) (b : ι → Bool) :
    (averaging pos ρ b).mean (dimensions P) ≤ 324 * D ^ 3 := by
  let A := averaging pos ρ b
  have zeroth : A.moment (range (A.N + D)) 0 ≤ 2 * D := by
    simp only [Averaging.moment, pow_zero, one_mul]
    exact sum_pow_le pos _
  have second : A.moment (range (A.N + D)) 2 ≤ 64 * D ^ 3 := sum_sq_mul_pow_le pos _
  have overlaps : A.moment (range (A.N + D)) 2 + 2 * A.moment (range (A.N + D)) 0 / (1 / D / 2) ^ 2 ≤ 80 * D ^ 3 :=
    calc _ ≤ (64 * D ^ 3 + 2 * (2 * D) / (1 / D / 2) ^ 2 : ℝ) := by gcongr
      _ = _ := by field_simp; ring
  have σ := A.total_sigma_le fun _ => banded hP
  have τ := A.total_tau_le fun _ => banded hP
  have κ := A.total_kappa_le fun _ => banded hP
  simp only [Fintype.card_unit, Nat.cast_one, one_mul, show A.box.radius 2 = 1 from rfl, Averaging.total] at σ τ κ
  have cube : (D : ℝ) ≤ D ^ 3 := le_self_pow₀ (Nat.one_le_cast.2 pos) (by norm_num)
  unfold dimensions
  simp only [sum_add_distrib, Averaging.mean_add]
  linarith [σ.trans overlaps, τ.trans overlaps]

/-- For each choice of the parameters, the level-two sum of the smoothed score is `O(D)` times the total of the dimensions. -/
theorem sum_second_difference_le (hP : HasCubeDegreeLE P D) {pos : 1 ≤ D} {t : Params} (mem : t ∈ box pos) (ρ : Restriction ι) :
    ∑ i, ∑ j, |difference i (difference j (smoothedScore t.α t.q P)) ρ| ≤
      2 * exp 13 * D * (unif (ι → Bool)).ex fun b => (averaging pos ρ b).series (dimensions (translate b P)) t := by
  have range := inRange mem
  have losses (b : ι → Bool) :
      t.q ^ D * ∑ i, ∑ j, |lossSeries P ρ b i j t| ≤ (averaging pos ρ b).series (dimensions (translate b P)) t := by
    unfold dimensions
    simp only [Averaging.series, Profile.gen_sum, mul_sum, sum_comm (s := Finset.range _)]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_pos t.q_pos D).le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [Profile.gen, abs_mul, abs_of_pos (pow_pos t.q_pos r), ← mul_assoc, ← pow_add, add_comm D]
    exact mul_le_mul_of_nonneg_left (abs_restrictionSum_le ((averaging pos ρ b).factor_nonneg t mem) fun _ =>
      (banded (degree_translate hP b) (mem_range.1 hr)).triangular.abs_loss_le i j) (pow_pos t.q_pos _).le
  have scale : (t.α ^ 2 * (1 - t.q))⁻¹ ≤ 2 * exp 13 * D * t.q ^ D :=
    calc _ ≤ (exp (-5) ^ 2 * (1 / D / 2))⁻¹ := by gcongr; exacts [range.le_α, (range.gap pos).1]
      _ = 2 * exp 13 * D * exp (-(3 * (1 / D))) ^ D := by
          rw [← exp_nat_mul, ← exp_nat_mul]
          field_simp
          norm_num [← exp_add]
      _ ≤ _ := by gcongr; exact range.le_q
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => abs_second_difference_le hP (range.q_lt pos) ρ i j).trans ?_
  simp only [← sum_div, ← Law.ex_sum]
  rw [div_eq_inv_mul, ← Law.ex_const_mul, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun b => (mul_le_mul_of_nonneg_right scale (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (losses b) (by positivity)

/-! ## The function Ψ -/

@[fun_prop] theorem continuous_difference {Ψ : Params → Restriction ι → ℝ} (h : ∀ ρ, Continuous (Ψ · ρ)) (i : ι)
    (ρ : Restriction ι) : Continuous fun t => difference i (Ψ t) ρ := by
  unfold difference
  split_ifs
  exacts [((h _).sub (h _)).div_const 2, continuous_const]

theorem difference_mean (box : Box) {Ψ : Params → Restriction ι → ℝ} (h : ∀ ρ, Continuous (Ψ · ρ)) (i : ι) :
    difference i (fun ρ => box.mean (Ψ · ρ)) = fun ρ => box.mean fun t => difference i (Ψ t) ρ := by
  ext ρ
  unfold difference
  split_ifs
  · simp only [div_eq_inv_mul, box.mean_const_mul, box.mean_sub (h _) (h _)]
  · rw [box.mean_const]

/-- Proposition 5.2 over an infinite field. -/
theorem levelTwoWithin [Infinite K] (hP : HasCubeDegreeLE P d) (pos : 1 ≤ D) (le : d ≤ D) :
    LevelTwoWithin (3 * d / D) (324 * exp 13 * D ^ 4) (accepts P) := by
  -- The series for the score diverges outside the box, but on the box it agrees with a continuous function.
  obtain ⟨Ψ, cont, smoothed⟩ : ∃ Ψ : Params → Restriction ι → ℝ,
      (∀ ρ, Continuous (Ψ · ρ)) ∧ ∀ t ∈ box pos, Ψ t = smoothedScore (Params.α t) (Params.q t) P := by
    choose f cont eq using exists_continuous_hilbertSeries P
    refine ⟨fun t ρ => restrictionSum (fun i => transition t.α t.q (ρ i)) (f · t.q), fun ρ => ?_, fun t mem => ?_⟩
    · refine continuous_restrictionSum (fun i s => ?_) fun ρ => (cont ρ).comp Params.continuous_q
      cases ρ i <;> cases s <;> simp only [transition, Params.α] <;> fun_prop
    · simp only [eq _ _ (Params.q_pos t) ((inRange mem).q_lt pos)]
      rfl
  refine ⟨fun ρ => (box pos).mean (Ψ · ρ), fun ρ => ⟨?_, ?_⟩⟩
  · have close (t : Params) (mem : t ∈ box pos) : Ψ t ρ - meanOn (accepts P) ρ ∈ Set.Icc 0 (3 * d / D : ℝ) := by
      have range := inRange mem
      obtain ⟨lower, upper⟩ := smoothedScore_surplus hP t.q_pos (range.q_lt pos) (exp_pos _).le range.α_le ρ
      rw [smoothed t mem]
      exact ⟨lower, upper.trans ((mul_le_mul_of_nonneg_left (range.gap pos).2 d.cast_nonneg).trans_eq (by ring))⟩
    rw [← (box pos).mean_const (meanOn _ ρ), ← Box.mean_sub _ (cont ρ) continuous_const]
    exact Box.mean_mem _ ((cont ρ).sub continuous_const) close
  · have second (i j : ι) : Continuous fun t => |difference i (difference j (Ψ t)) ρ| :=
      (continuous_difference (continuous_difference cont j) i ρ).abs
    have rows (i : ι) := continuous_finsetSum univ fun j _ => second i j
    simp only [difference_mean _ cont, difference_mean _ (continuous_difference cont _)]
    calc _ ≤ (box pos).mean fun t => ∑ i, ∑ j, |difference i (difference j (Ψ t)) ρ| := by
          simp only [Box.mean_sum _ _ rows, Box.mean_sum _ _ (second _)]
          exact sum_le_sum fun i _ => sum_le_sum fun j _ => Box.abs_mean_le _ _
      _ ≤ (box pos).mean fun t => 2 * exp 13 * D *
            (unif (ι → Bool)).ex fun b => (averaging pos ρ b).series (dimensions (translate b P)) t :=
          Box.mean_mono _ (continuous_finsetSum _ fun i _ => rows i) (by simp only [ex_unif]; fun_prop) fun t mem =>
            smoothed t mem ▸ sum_second_difference_le (hP.mono le) mem ρ
      _ ≤ 2 * exp 13 * D * (324 * D ^ 3) := by
          rw [Box.mean_const_mul, Box.mean_ex _ _ fun b => Averaging.continuous_series _ _]
          gcongr
          exact Law.ex_le_const _ fun b => mean_dimensions_le (degree_translate (hP.mono le) b) pos ρ b
      _ = _ := by ring

end Score

/-- **Proposition 5.2.** Up to an error `3 d / D`, the inputs at which a polynomial of degree `d` does not vanish have level-two
sum `O(D⁴)`, in any number of variables and over any field. -/
theorem levelTwoWithin_accepts : ∃ C : ℝ, 0 < C ∧ ∀ (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → K)
    (d D : ℕ), HasCubeDegreeLE P d → 1 ≤ D → LevelTwoWithin (3 * d / D) (C * D ^ 4) (accepts P) := by
  refine ⟨324 * exp 13, by positivity, fun K ι _ _ _ P d D hP pos => ?_⟩
  rcases le_total d D with le | le
  · -- Extending the field does not change which inputs are accepted.
    have same : accepts (fun x => algebraMap K (AlgebraicClosure K) (P x)) = accepts P := funext fun x => by
      by_cases zero : P x = 0 <;> simp [accepts, zero]
    exact same ▸ Score.levelTwoWithin (hP.map _) pos le
  · -- An error of 1 allows a constant function.
    have error : (1 : ℝ) ≤ 3 * d / D := (one_le_div (by positivity)).2 (by exact_mod_cast by omega)
    have bounds (x) : accepts P x ∈ Set.Icc 0 1 := by by_cases zero : P x = 0 <;> simp [accepts, zero]
    exact ⟨fun _ => 1, fun ρ => ⟨⟨sub_nonneg.2 (Law.ex_le_const _ fun _ => (bounds _).2),
      (sub_le_self _ (Law.ex_nonneg _ _ fun _ => (bounds _).1)).trans error⟩, by simp [difference]; positivity⟩⟩

end Forrelation
