import CoinFlipping.Definitions

/-!
# Countable distributions

Expectations, probabilities and independent samples for a `PMF`. Messages come from arbitrary types, which carry no
σ-algebra, so we write an expectation as a series and not as an integral.
-/

noncomputable section

namespace CoinFlipping

open scoped ENNReal

variable {α β γ ι κ : Type} {μ : PMF α}

/-! ## Expectations -/

/-- The expectation of a nonnegative function. -/
def expect (μ : PMF α) (φ : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, μ a * φ a

@[simp] theorem expect_const (μ : PMF α) (c : ℝ≥0∞) : (expect μ fun _ => c) = c := by
  simp [expect, ENNReal.tsum_mul_right]

theorem expect_add (μ : PMF α) (φ ψ : α → ℝ≥0∞) : (expect μ fun a => φ a + ψ a) = expect μ φ + expect μ ψ := by
  simp only [expect, mul_add, ENNReal.tsum_add]

theorem expect_mul_const (μ : PMF α) (φ : α → ℝ≥0∞) (c : ℝ≥0∞) : (expect μ fun a => φ a * c) = expect μ φ * c := by
  simp only [expect, ← mul_assoc, ENNReal.tsum_mul_right]

theorem expect_mono {φ ψ : α → ℝ≥0∞} (h : ∀ a ∈ μ.support, φ a ≤ ψ a) : expect μ φ ≤ expect μ ψ := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · exact mul_le_mul' le_rfl (h a ha)

theorem expect_congr {φ ψ : α → ℝ≥0∞} (h : ∀ a ∈ μ.support, φ a = ψ a) : expect μ φ = expect μ ψ :=
  (expect_mono fun a ha => (h a ha).le).antisymm (expect_mono fun a ha => (h a ha).ge)

theorem expect_le {φ : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ μ.support, φ a ≤ c) : expect μ φ ≤ c :=
  (expect_mono h).trans (expect_const μ c).le

@[simp] theorem expect_pure (a : α) (φ : α → ℝ≥0∞) : expect (PMF.pure a) φ = φ a := by
  rw [expect, tsum_eq_single a fun b hb => by simp [hb]]
  simp

@[simp] theorem expect_bind (μ : PMF α) (f : α → PMF β) (φ : β → ℝ≥0∞) :
    expect (μ.bind f) φ = expect μ fun a => expect (f a) φ := by
  simp only [expect, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

@[simp] theorem expect_map (μ : PMF α) (f : α → β) (φ : β → ℝ≥0∞) :
    expect (μ.map f) φ = expect μ fun a => φ (f a) := by
  simp [PMF.map]

theorem apply_eq_expect [DecidableEq α] (μ : PMF α) (a : α) : μ a = expect μ fun b => if b = a then 1 else 0 := by
  rw [expect, tsum_eq_single a fun b hb => by simp [hb]]
  simp

theorem ext_expect {μ ν : PMF α} (h : ∀ φ, expect μ φ = expect ν φ) : μ = ν := by
  classical
  exact PMF.ext fun a => by rw [apply_eq_expect, h, ← apply_eq_expect]

/-! ## Probabilities -/

theorem prob_nonneg (μ : PMF α) (E : α → Prop) : 0 ≤ prob μ E := ENNReal.toReal_nonneg

theorem toOuterMeasure_ne_top (μ : PMF α) (s : Set α) : μ.toOuterMeasure s ≠ ∞ :=
  μ.toOuterMeasure_apply s ▸ μ.tsum_coe_indicator_ne_top s

theorem ofReal_prob (μ : PMF α) (E : α → Prop) [DecidablePred E] :
    ENNReal.ofReal (prob μ E) = expect μ fun a => if E a then 1 else 0 := by
  rw [prob, ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _), μ.toOuterMeasure_apply]
  exact tsum_congr fun a => by by_cases h : E a <;> simp [h]

theorem prob_mono {E F : α → Prop} (h : ∀ a ∈ μ.support, E a → F a) : prob μ E ≤ prob μ F :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toOuterMeasure_mono fun a ha => h a ha.2 ha.1)

@[simp] theorem prob_map (μ : PMF α) (f : α → β) (E : β → Prop) : prob (μ.map f) E = prob μ fun a => E (f a) :=
  congrArg ENNReal.toReal (μ.toOuterMeasure_map_apply f _)

theorem prob_not (μ : PMF α) (E : α → Prop) : (prob μ fun a => ¬E a) = 1 - prob μ E := by
  classical
  have total : ENNReal.ofReal ((prob μ fun a => ¬E a) + prob μ E) = 1 := by
    rw [ENNReal.ofReal_add (prob_nonneg _ _) (prob_nonneg _ _), ofReal_prob, ofReal_prob, ← expect_add]
    exact (expect_congr fun a _ => by by_cases h : E a <;> simp [h]).trans (expect_const μ 1)
  rw [eq_sub_iff_add_eq, ← ENNReal.toReal_ofReal (add_nonneg (prob_nonneg _ _) (prob_nonneg _ _)), total]
  rfl

theorem prob_le_one (μ : PMF α) (E : α → Prop) : prob μ E ≤ 1 := by
  linarith [prob_not μ E, prob_nonneg μ fun a => ¬E a]

theorem prob_eq_one {E : α → Prop} (h : ∀ a ∈ μ.support, E a) : prob μ E = 1 :=
  congrArg ENNReal.toReal ((μ.toOuterMeasure_apply_eq_one_iff {a | E a}).2 h)

/-! ## Independent samples -/

variable [Fintype ι] [Fintype κ] {A B : ι → Type}

theorem independent_apply (μ : ∀ i, PMF (A i)) (x : ∀ i, A i) : independent μ x = ∏ i, μ i (x i) := rfl

theorem mem_support_independent {μ : ∀ i, PMF (A i)} {x : ∀ i, A i} :
    x ∈ (independent μ).support ↔ ∀ i, x i ∈ (μ i).support := by
  simp [independent_apply, Finset.prod_eq_zero_iff]

theorem expect_independent_prod (μ : ∀ i, PMF (A i)) (S : Finset ι) (φ : ∀ i, A i → ℝ≥0∞) :
    (expect (independent μ) fun x => ∏ i ∈ S, φ i (x i)) = ∏ i ∈ S, expect (μ i) (φ i) := by
  classical
  have extend (g : ι → ℝ≥0∞) : ∏ i ∈ S, g i = ∏ i, if i ∈ S then g i else 1 := (Fintype.prod_ite_mem S g).symm
  simp only [extend, expect, independent_apply, ← Finset.prod_mul_distrib]
  rw [tsum_pi_prod fun i a => μ i a * if i ∈ S then φ i a else 1]
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

/-- Samples are independent if the expectation of a product is the product of the expectations. -/
theorem eq_independent {ν : PMF (∀ i, A i)} {μ : ∀ i, PMF (A i)}
    (h : ∀ φ : ∀ i, A i → ℝ≥0∞, (expect ν fun x => ∏ i, φ i (x i)) = ∏ i, expect (μ i) (φ i)) : ν = independent μ := by
  classical
  refine PMF.ext fun x => ?_
  rw [independent_apply, Finset.prod_congr rfl fun i _ => apply_eq_expect (μ i) (x i), ← h, apply_eq_expect]
  simp [Fintype.prod_boole, funext_iff]

theorem independent_map (μ : ∀ i, PMF (A i)) (f : ∀ i, A i → B i) :
    ((independent μ).map fun x i => f i (x i)) = independent fun i => (μ i).map (f i) :=
  eq_independent fun φ => by simpa only [expect_map] using expect_independent_prod μ _ fun i a => φ i (f i a)

theorem independent_map_apply (μ : ∀ i, PMF (A i)) (i : ι) : ((independent μ).map fun x => x i) = μ i := by
  classical
  refine ext_expect fun φ => ?_
  simpa using expect_independent_prod μ {i} (Function.update (fun _ _ => 0) i φ)

/-- Samples with distinct indices are independent. -/
theorem independent_map_comp (μ : ι → PMF α) {e : κ → ι} (he : Function.Injective e) :
    ((independent μ).map fun x k => x (e k)) = independent fun k => μ (e k) :=
  eq_independent fun φ => by
    simpa [he.extend_apply] using expect_independent_prod μ (Finset.univ.map ⟨e, he⟩) (Function.extend e φ 0)

/-- It makes no difference if each coordinate is read from a different copy of the experiment. -/
theorem independent_map_select (μ : ι → PMF α) (copy : ι → κ) :
    ((independent fun _ : κ => independent μ).map fun z i => z (copy i) i) = independent μ := by
  classical
  refine eq_independent fun φ => ?_
  have split (z : κ → ι → α) : ∏ i, φ i (z (copy i) i) = ∏ k, ∏ i with copy i = k, φ i (z k i) := by
    rw [← Finset.prod_fiberwise Finset.univ copy]
    exact Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  simp only [expect_map, split]
  rw [expect_independent_prod _ _ fun k (x : ι → α) => ∏ i with copy i = k, φ i (x i)]
  simp only [expect_independent_prod]
  exact Finset.prod_fiberwise _ _ _

end CoinFlipping
