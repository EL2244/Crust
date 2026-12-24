import Shared.Probability.Basic
import Shared.Probability.Measure.Integral

/-!
# Sampling a grid from a product space

Draw `m + 1` independent points from each factor, and form their product, the grid. Two grid points whose indices
differ in every coordinate are independent. So the fraction of the grid that lies in a measurable set has variance at
most `n / (m + 1)`, and some grid is typical for finitely many sets at once.
-/

noncomputable section

namespace CoinFlipping

open MeasureTheory ProbabilityTheory

/-! ## Integrating a finite average -/

section Average

variable {α Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {F : α → Ω → ℝ}

private theorem integrable_ex (ρ : Law α) (h : ∀ a, Integrable (F a) ν) :
    Integrable (fun ω => ρ.ex fun a => F a ω) ν := by
  simp only [Law.ex_eq_sum_support]
  exact integrable_finsetSum _ fun a _ => (h a).const_mul _

private theorem integral_ex (ρ : Law α) (h : ∀ a, Integrable (F a) ν) :
    ∫ ω, (ρ.ex fun a => F a ω) ∂ν = ρ.ex fun a => ∫ ω, F a ω ∂ν := by
  simp only [Law.ex_eq_sum_support, ← integral_const_mul]
  exact integral_finsetSum _ fun a _ => (h a).const_mul _

end Average

/-! ## A random grid -/

/-- A grid: a list of `m + 1` points in each factor. -/
abbrev Grid {n : ℕ} (X : Fin n → Type) (m : ℕ) := ∀ p : Fin n × Fin (m + 1), X p.1

namespace Grid

variable {n m : ℕ} {X : Fin n → Type}

/-- The point of the grid `ω` with indices `a`. -/
def point (a : Fin n → Fin (m + 1)) (ω : Grid X m) (i : Fin n) : X i := ω (i, a i)

/-- The mean of a function over the grid. -/
def mean (c : (∀ i, X i) → ℝ) (ω : Grid X m) : ℝ := (unif _).ex fun a => c (point a ω)

variable [∀ i, MeasurableSpace (X i)]

theorem measurable_point (a : Fin n → Fin (m + 1)) : Measurable (point (X := X) a) :=
  Measurable.of_eval fun i => measurable_pi_apply (i, a i)

variable (μ : ∀ i, Measure (X i))

/-- The distribution of a grid of independent samples. -/
abbrev random (m : ℕ) : Measure (Grid X m) := Measure.pi fun p => μ p.1

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem iIndepFun_samples : iIndepFun (fun p (ω : Grid X m) => ω p) (random μ m) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

/-- Each point of a random grid is a random point. -/
theorem measurePreserving_point (a : Fin n → Fin (m + 1)) : MeasurePreserving (point a) (random μ m) (Measure.pi μ) := by
  have independent := (iIndepFun_samples μ).precomp (g := fun i => (i, a i)) fun _ _ => congrArg Prod.fst
  refine ⟨measurable_point a, (independent.map_fun_eq_pi_map fun _ => (measurable_pi_apply _).aemeasurable).trans ?_⟩
  exact congrArg _ (funext fun i => (measurePreserving_eval (fun p : Fin n × Fin (m + 1) => μ p.1) (i, a i)).map_eq)

/-- Points whose indices differ in every coordinate are independent. -/
theorem indepFun_point {a a' : Fin n → Fin (m + 1)} (differ : ∀ i, a i ≠ a' i) :
    IndepFun (point a) (point a') (random μ m) := by
  let indices (a : Fin n → Fin (m + 1)) : Finset (Fin n × Fin (m + 1)) := {p | p.2 = a p.1}
  have read (a) : Measurable fun (ω : ∀ p : indices a, X p.1.1) i => ω ⟨(i, a i), by simp [indices]⟩ :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact ((iIndepFun_samples μ).indepFun_finset (indices a) (indices a')
    (Finset.disjoint_filter.2 fun p _ h => h ▸ differ p.1) measurable_pi_apply).comp (read a) (read a')

/-- The mean of a centered function over a random grid has second moment at most `n / (m + 1)`. -/
theorem second_moment {c : (∀ i, X i) → ℝ} (measurable : Measurable c) (bounded : ∀ x, |c x| ≤ 1)
    (centered : ∫ x, c x ∂Measure.pi μ = 0) :
    Integrable (fun ω => mean c ω ^ 2) (random μ m) ∧ ∫ ω, mean c ω ^ 2 ∂random μ m ≤ n / (m + 1) := by
  have square (ω : Grid X m) :
      mean c ω ^ 2 = (unif _).ex fun a => (unif _).ex fun a' => c (point a' ω) * c (point a ω) := by
    simp only [Law.ex_mul_const, Law.ex_const_mul, sq, mean]
  have small (x y) : |c x * c y| ≤ 1 := (abs_mul _ _).trans_le (mul_le_one₀ (bounded x) (abs_nonneg _) (bounded y))
  have term (a a') : Integrable (fun ω => c (point a' ω) * c (point a ω)) (random μ m) :=
    .of_bounded ((measurable.comp (measurable_point a')).mul (measurable.comp (measurable_point a))) fun _ => small _ _
  simp only [square]
  refine ⟨integrable_ex _ fun a => integrable_ex _ (term a), ?_⟩
  rw [integral_ex _ fun a => integrable_ex _ (term a)]
  refine Law.ex_le_const _ fun a => ?_
  -- Only the points that share an index with `a` contribute.
  calc _ ≤ (unif (Fin n → Fin (m + 1))).pr fun a' => ∃ i, a' i = a i := by
        rw [integral_ex _ (term a), Law.pr_eq]
        refine Law.ex_mono _ fun a' => ?_
        split_ifs with shared
        · exact (le_abs_self _).trans (abs_integral_le_const fun _ => small _ _)
        · rw [(indepFun_point μ (not_exists.1 shared)).integral_fun_comp_mul_comp (measurable_point a').aemeasurable
              (measurable_point a).aemeasurable measurable.aestronglyMeasurable measurable.aestronglyMeasurable,
            ← integral_map (measurable_point a).aemeasurable measurable.aestronglyMeasurable,
            (measurePreserving_point μ a).map_eq, centered, mul_zero]
    _ ≤ Fintype.card (Fin n) * (1 / Fintype.card (Fin (m + 1)) : ℝ) := Law.pr_exists_le_card_mul_const _ fun i => by
        rw [unif_fun, Law.pr_pi_apply (fun _ => unif (Fin (m + 1))) i (· = a i), pr_unif_eq]
    _ = n / (m + 1) := by simp [div_eq_mul_inv]

/-- Some grid avoids a given null set, and has at most about its share of each of finitely many events. -/
theorem exists_typical {κ : Type} [Finite κ] {E : κ → Set (∀ i, X i)} (hE : ∀ k, MeasurableSet (E k))
    {Z : Set (∀ i, X i)} (null : Measure.pi μ Z = 0) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (m : ℕ) (ω : Grid X m), (∀ a, point a ω ∉ Z) ∧
      ∀ k, ((unif _).pr fun a => point a ω ∈ E k) ≤ (Measure.pi μ).real (E k) + ξ := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨m, hm⟩ := exists_nat_gt (Fintype.card κ * n / ξ ^ 2)
  let c (k : κ) (x : ∀ i, X i) : ℝ := (if x ∈ E k then 1 else 0) - (Measure.pi μ).real (E k)
  have indicator (k : κ) : Measurable fun x => if x ∈ E k then (1 : ℝ) else 0 :=
    measurable_const.indicator (hE k)
  have moment (k : κ) := second_moment (m := m) μ (c := c k) ((indicator k).sub measurable_const)
    (fun x => abs_sub_le_of_nonneg_of_le (by positivity) (by split_ifs <;> simp) measureReal_nonneg measureReal_le_one)
    (by rw [integral_sub (.of_bounded (indicator k) (C := 1) fun x => by split_ifs <;> simp) (integrable_const _),
          integral_ite_one (p := (· ∈ E k)) (hE k)]
        simp [integral_const])
  -- Some grid that avoids `Z` has at most the expected sum of squared errors.
  obtain ⟨ω, avoids, small⟩ := exists_notMem_null_le_integral (integrable_finsetSum Finset.univ fun k _ => (moment k).1)
    (measure_iUnion_null fun a => (measurePreserving_point μ a).preimage_null null)
  refine ⟨m, ω, by simpa using avoids, fun k => ?_⟩
  have error : mean (c k) ω ^ 2 ≤ ξ ^ 2 := calc
    _ ≤ ∑ k, mean (c k) ω ^ 2 := Finset.single_le_sum (fun k _ => sq_nonneg (mean (c k) ω)) (Finset.mem_univ k)
    _ ≤ ∑ k, ∫ ω, mean (c k) ω ^ 2 ∂random μ m := small.trans_eq (integral_finsetSum _ fun k _ => (moment k).1)
    _ ≤ Fintype.card κ * (n / (m + 1)) := (Finset.sum_le_sum fun k _ => (moment k).2).trans (by simp)
    _ ≤ ξ ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (by positivity)).1 hm, sq_nonneg ξ]
  have := le_of_pow_le_pow_left₀ two_ne_zero hξ.le error
  rw [mean, Law.ex_sub, Law.ex_const, ← Law.pr_eq] at this
  linarith

end Grid

end CoinFlipping
