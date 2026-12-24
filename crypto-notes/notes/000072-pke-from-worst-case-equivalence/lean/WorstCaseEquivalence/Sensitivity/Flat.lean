import WorstCaseEquivalence.Sensitivity.Blur

/-!
# No attacker notices a blur along the stripes

Suppose that a function has periods that are much shorter than the noise. Then, after blurring, it is flat in every direction
that these periods span. The paper gets this from the Fourier expansion (8.5) and the tail bounds of Lemma 8.4. Here we argue
directly: a move in such a direction is a period plus a short move, and a blurred function changes little over a short move.
So each blur divides the variation along those directions by 16.
-/

noncomputable section
namespace WorstCaseEquivalence.Grid
open Function

variable {ι κ : Type} [Fintype ι] [Fintype κ] {w : ℕ} {f : (ι → ℤ) → ℝ} {ω : ℝ} {U : Submodule ℚ (ι → ℚ)} {t : κ → ι → ℤ}

/-- The directions that the vectors `t i` span. -/
abbrev directions (t : κ → ι → ℤ) : Submodule ℚ (ι → ℚ) := Submodule.span ℚ (Set.range fun i p => (t i p : ℚ))

/-- A vector, rounded down to the grid. -/
def rounded (v : ι → ℚ) : ι → ℤ := fun p => ⌊v p⌋

omit [Fintype ι] in
theorem abs_sub_rounded_le (v : ι → ℚ) (p : ι) : |(v p : ℝ) - rounded v p| ≤ 1 := by
  have : |v p - rounded v p| ≤ 1 := Int.abs_fract.trans_le (Int.fract_lt_one _).le
  exact_mod_cast this

theorem steps_rounded_le (v : ι → ℚ) : steps (rounded v) ≤ ∑ p, |(v p : ℝ)| + Fintype.card ι := by
  refine (Finset.sum_le_sum fun p _ => (?_ : _ ≤ |(v p : ℝ)| + 1)).trans (by simp [Finset.sum_add_distrib])
  linarith [abs_sub_rounded_le v p, abs_sub_abs_le_abs_sub (rounded v p : ℝ) (v p), abs_sub_comm (v p : ℝ) (rounded v p)]

/-- `f` varies by at most `ω` along the directions `U`. -/
def FlatAlong (U : Submodule ℚ (ι → ℚ)) (f : (ι → ℤ) → ℝ) (ω : ℝ) : Prop := ∀ x, ∀ v ∈ U, |f (x + rounded v) - f x| ≤ ω

/-- Modulo the periods, every move in their span is short. -/
theorem exists_short_move (periodic : ∀ i, Periodic f (t i)) {v : ι → ℚ} (hv : v ∈ directions t) :
    ∃ v' ∈ directions t, ∑ p, |v' p| ≤ (∑ i, ∑ p, |t i p| : ℤ) ∧ ∀ x, f (x + rounded v) = f (x + rounded v') := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hv
  refine ⟨_, (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨fun i => Int.fract (c i), rfl⟩, ?_, fun x => ?_⟩
  · push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.abs_fract.trans_le (Int.fract_lt_one _).le)
  · have period : Periodic f (∑ i, ⌊c i⌋ • t i) :=
      Finset.sum_induction _ _ (fun _ _ => Periodic.add_period) (periodic_with_period_zero f) fun i _ => (periodic i).zsmul _
    refine (congrArg f (funext fun p => ?_)).trans (period _)
    simp only [Pi.add_apply, rounded, add_assoc, ← Int.floor_add_intCast]
    simp [Finset.sum_apply, sub_mul, Int.fract, -Int.self_sub_floor]

/-- A slowly changing function that is flat along `U` is within `ω` of one that is constant along `U`, up to rounding: its
infimum along `U`. -/
theorem FlatAlong.exists_level {ℓ : ℝ} (flat : FlatAlong U f ω) (hℓ : 0 ≤ ℓ) (slow : ∀ x y, |f (x + y) - f x| ≤ ℓ * steps y) :
    ∃ level : (ι → ℤ) → ℝ, FlatAlong U level (ℓ * Fintype.card ι) ∧ ∀ x, level x ≤ f x ∧ f x - ω ≤ level x := by
  have lower (x) (v : U) : f x - ω ≤ f (x + rounded v.1) := by linarith [(abs_le.1 (flat x v v.2)).1]
  have le (x) (v : U) : ⨅ v : U, f (x + rounded v.1) ≤ f (x + rounded v.1) :=
    ciInf_le (f := fun v : U => f (x + rounded v.1)) ⟨f x - ω, by rintro _ ⟨v, rfl⟩; exact lower x v⟩ v
  have twice (x) (v v' : ι → ℚ) : |f (x + rounded (v + v')) - f (x + rounded v + rounded v')| ≤ ℓ * Fintype.card ι := by
    have near : steps (rounded (v + v') - rounded v - rounded v') ≤ Fintype.card ι := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans (by simp)
      have := Int.le_floor_add (v p) (v' p)
      have := Int.le_floor_add_floor (v p) (v' p)
      exact_mod_cast (abs_le.2 ⟨by omega, by omega⟩ : |⌊v p + v' p⌋ - ⌊v p⌋ - ⌊v' p⌋| ≤ 1)
    refine le_trans (le_of_eq ?_) ((slow (x + rounded v + rounded v') _).trans (mul_le_mul_of_nonneg_left near hℓ))
    congr 3
    abel
  refine ⟨fun x => ⨅ v : U, f (x + rounded v.1), fun x v hv => abs_sub_le_iff.2 ⟨?_, ?_⟩, fun x => ⟨?_, le_ciInf (lower x)⟩⟩
  · refine sub_le_comm.1 (le_ciInf fun v' => ?_)
    have := twice x v (v' - v)
    rw [add_sub_cancel] at this
    linarith [(abs_le.1 this).1, le (x + rounded v) ⟨v' - v, sub_mem v'.2 hv⟩]
  · refine sub_le_comm.1 (le_ciInf fun v' => ?_)
    linarith [(abs_le.1 (twice x v v')).2, le x ⟨v + v', add_mem hv v'.2⟩]
  · exact (le x 0).trans_eq (congrArg f (funext fun p => by simp [rounded]))

/-- The vectors `t i` are periods of `f`, and together they are much shorter than the width `w`. So is one step along each
axis. -/
structure ShortPeriods (w : ℕ) (t : κ → ι → ℤ) (f : (ι → ℤ) → ℝ) : Prop where
  periodic : ∀ i, Periodic f (t i)
  short : 32 * ∑ i, ∑ p, |t i p| ≤ w
  fine : 32 * Fintype.card ι ≤ w

theorem ShortPeriods.iterate (h : ShortPeriods w t f) (k : ℕ) : ShortPeriods w t ((blur w)^[k] f) :=
  ⟨fun i => periodic_iterate_blur (h.periodic i) k, h.short, h.fine⟩

variable [DecidableEq ι]

/-- **One blur divides the variation along the periods by 16,** up to rounding. -/
theorem ShortPeriods.flatAlong_blur (h : ShortPeriods w t f) (slow : ∀ x y, |f (x + y) - f x| ≤ 1 / (w + 1) * steps y)
    (flat : FlatAlong (directions t) f ω) : FlatAlong (directions t) (blur w f) (ω / 16 + Fintype.card ι / (w + 1)) := by
  intro x v hv
  have nonneg : 0 ≤ ω := (abs_nonneg _).trans (flat x v hv)
  obtain ⟨level, constant, near⟩ := flat.exists_level (by positivity) slow
  obtain ⟨v', hv', short, same⟩ := exists_short_move (f := blur w f) (h.iterate 1).periodic hv
  have few : steps (rounded v') ≤ (w + 1) / 16 := by
    have h₁ : ∑ p, |(v' p : ℝ)| ≤ (∑ i, ∑ p, |t i p| : ℤ) := by exact_mod_cast short
    have h₂ : 32 * ((∑ i, ∑ p, |t i p| : ℤ) : ℝ) ≤ w := by exact_mod_cast h.short
    have h₃ : 32 * (Fintype.card ι : ℝ) ≤ w := by exact_mod_cast h.fine
    linarith [steps_rounded_le v']
  have split (x) : blur w f x = blur w (fun x => f x - level x) x + blur w level x := by simp [blur, Law.ex_sub]
  rw [same, split, split, add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_blur_sub_le (ω := ω) (fun a b => abs_le.2 ⟨?_, ?_⟩) _ _).trans
      ((mul_le_mul_of_nonneg_left few (by positivity)).trans_eq (by field_simp)) <;>
      linarith [(near a).1, (near a).2, (near b).1, (near b).2]
  · refine Law.abs_ex_sub_le_const _ fun z => ?_
    rw [add_right_comm]
    exact (constant _ _ hv').trans_eq (by ring)

theorem ShortPeriods.flatAlong (h : ShortPeriods w t f) (bounded : ∀ x y, |f x - f y| ≤ 1) (k : ℕ) :
    FlatAlong (directions t) ((blur w)^[k + 1] f) (1 / 16 ^ k + 2 * (Fintype.card ι / (w + 1))) := by
  have nonneg : (0 : ℝ) ≤ Fintype.card ι / (w + 1) := div_nonneg (Nat.cast_nonneg _) (by positivity)
  induction k with
  | zero => exact fun x v _ => (abs_iterate_blur_sub_le bounded _ _ _).trans (by simpa using nonneg)
  | succ k ih =>
    intro x v hv
    rw [iterate_succ_apply']
    refine ((h.iterate (k + 1)).flatAlong_blur ?_ ih x v hv).trans ?_
    · rw [iterate_succ_apply']
      exact abs_blur_sub_le (abs_iterate_blur_sub_le bounded k)
    · rw [pow_succ, ← div_div]
      linarith

/-- **The gradient is nearly orthogonal to the periods.** To see this, compare the function at two points whose distance is a
small fraction `η` of the width. Here `ρ` bounds the effect of rounding. -/
theorem ShortPeriods.slope_le (h : ShortPeriods w t f) (bounded : ∀ x y, |f x - f y| ≤ 1) {k : ℕ} (hk : 0 < k) {v : ι → ℚ}
    (hv : v ∈ directions t) {V η ρ : ℝ} (hV : ∑ p, |(v p : ℝ)| ≤ V) (hη : 0 ≤ η) (rational : ∃ r : ℚ, r = η)
    (hρ : Fintype.card ι / (w + 1) ≤ ρ) (x : ι → ℤ) :
    η * |∑ p, v p * slope w ((blur w)^[k] f) x p| ≤ 1 / 16 ^ k + 3 * ρ + 2 * (η * V + ρ) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨η, rfl⟩ := rational
  have pos : (0 : ℝ) < w + 1 := by positivity
  have flat := h.flatAlong bounded (k + 1) x _ (Submodule.smul_mem _ (η * (w + 1)) hv)
  have entry (p) : (((η * (w + 1)) • v) p : ℝ) = η * (w + 1) * v p := by simp
  generalize (η * (w + 1)) • v = y at flat entry
  have linear := taylor_blur (w := w) (abs_iterate_blur_sub_le (w := w) bounded k) x (rounded y)
  have small := abs_slope_le (w := w) (abs_iterate_blur_sub_le (w := w) bounded (k + 1)) x
  simp only [iterate_succ_apply'] at flat small ⊢
  generalize slope w (blur w ((blur w)^[k] f)) x = s at *
  have length : (steps (rounded y) / (w + 1)) ^ 2 ≤ (η * V + ρ) ^ 2 := by
    refine pow_le_pow_left₀ (div_nonneg (steps_nonneg _) pos.le)
      ((div_le_div_of_nonneg_right (steps_rounded_le y) pos.le).trans ?_) 2
    simp only [entry, abs_mul, abs_of_nonneg hη, abs_of_pos pos, ← Finset.mul_sum, add_div]
    exact add_le_add (le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hV hη)) hρ
  have rounding : |η * ∑ p, v p * s p - ∑ p, rounded y p * (s p / (w + 1))| ≤ ρ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 / (w + 1 : ℝ)) fun p _ => ?_).trans
      (by simpa [div_eq_mul_inv] using hρ))
    rw [show η * (v p * s p) - rounded y p * (s p / (w + 1)) = (y p - rounded y p) * s p / (w + 1) by rw [entry]; field_simp,
      abs_div, abs_of_pos pos, abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (abs_sub_rounded_le y p) (abs_nonneg _) (small p)) pos.le
  rw [← abs_of_nonneg hη, ← abs_mul, abs_of_nonneg hη]
  rw [abs_le] at flat linear rounding ⊢
  constructor <;> linarith

end WorstCaseEquivalence.Grid
