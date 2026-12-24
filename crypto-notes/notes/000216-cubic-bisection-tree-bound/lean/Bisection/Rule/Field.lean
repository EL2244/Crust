import Bisection.Background.Normal
import Bisection.Rule.Local
import Bisection.Rule.Variables

/-! # The field with all terms of its series (Section 7.1)

The rule sums the first `2 ^ 18` terms of the series (7.1), but it is the whole series that can be analyzed. It
converges almost surely, to a standard Gaussian that satisfies the recursion (7.2). -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Bisection

/-- Term `k` of the series (7.1) for the arc that leaves a branch. -/
def fieldTerm : ℕ → (BranchSite → ℝ) → ℝ
  | 0, ω => τ * ω .up
  | k + 1, ω => β * (fieldTerm k (behind ω false) + fieldTerm k (behind ω true))

/-- The sum of the first `n` terms. -/
def partialField (n : ℕ) (ω : BranchSite → ℝ) : ℝ := ∑ k ∈ range n, fieldTerm k ω

/-- The field on the arc that leaves a branch. -/
def branchField (ω : BranchSite → ℝ) : ℝ := ∑' k, fieldTerm k ω

/-- The field `X_e` on the arc `e = (u, i)`, with all terms of the series. -/
def idealField (Z : Site → ℝ) (u : Vertex) (i : Fin 3) : ℝ := branchField (branchVariables Z u i)

/-- The labels, with all terms of the series. -/
def idealLabels (Z : Site → ℝ) : Vertex → Label := labelsOf (idealField Z) Z

theorem partialField_succ (n : ℕ) (ω : BranchSite → ℝ) :
    partialField (n + 1) ω = τ * ω .up + β * (partialField n (behind ω false) + partialField n (behind ω true)) := by
  rw [partialField, sum_range_succ', add_comm]
  simp only [fieldTerm, ← mul_sum, sum_add_distrib, partialField]

/-- The field of the rule is a partial sum of the series. -/
theorem field_eq_partialField (Z : Site → ℝ) (n : ℕ) (u : Vertex) (i : Fin 3) :
    field Z n u i = partialField n (branchVariables Z u i) := by
  induction n generalizing u i with
  | zero => simp [field, partialField]
  | succ n ih =>
    rw [field, ih, ih, partialField_succ]
    rfl

/-! ## The law of the field -/

@[fun_prop] theorem measurable_fieldTerm (k : ℕ) : Measurable (fieldTerm k) := by
  change Measurable fun ω => fieldTerm k ω
  induction k <;> simp only [fieldTerm] <;> fun_prop

@[fun_prop] theorem measurable_partialField (n : ℕ) : Measurable (partialField n) :=
  measurable_fun_sum _ fun k _ => measurable_fieldTerm k

@[fun_prop] theorem measurable_branchField : Measurable branchField := .tsum measurable_fieldTerm

/-- The factor `2 β² = 1 - τ²`. -/
def decay : ℝ≥0 := .mk (1 - τ ^ 2) (by norm_num [τ])

@[simp] theorem coe_decay : (decay : ℝ) = 1 - τ ^ 2 := rfl

theorem decay_lt_one : decay < 1 := NNReal.coe_lt_coe.1 (by norm_num [τ])

/-- One step towards the top multiplies the variance by `decay`. -/
theorem hasLaw_gather {f : (BranchSite → ℝ) → ℝ} {v : ℝ≥0} (mf : Measurable f)
    (hf : HasLaw f (gaussianReal 0 v) (gaussians _)) :
    HasLaw (fun ω => β * (f (behind ω false) + f (behind ω true))) (gaussianReal 0 (decay * v)) (gaussians _) := by
  have each (b : Bool) : HasLaw (fun ω => f (behind ω b)) (gaussianReal 0 v) (gaussians _) :=
    hf.fun_comp (hasLaw_gaussians_comp (BranchSite.child_injective b))
  have independent : IndepFun (fun ω => f (behind ω false)) (fun ω => f (behind ω true)) (gaussians _) := by
    refine indepFun_of_dependsOn _ (s := Set.range (BranchSite.child false)) (by fun_prop) (by fun_prop) ?_ ?_
      disjoint_compl_right <;> exact fun ω ω' same => congrArg f (funext fun s => same _ (by simp))
  have both := independent.hasLaw_fun_add (each false) (each true)
  rw [gaussianReal_conv_gaussianReal] at both
  convert gaussianReal_const_mul both β using 2
  · simp
  · exact NNReal.eq (show (1 - τ ^ 2) * (v : ℝ) = β ^ 2 * (v + v) by rw [β_sq]; ring)

theorem hasLaw_fieldTerm (k : ℕ) : HasLaw (fieldTerm k) (gaussianReal 0 (decay ^ k * (1 - decay))) (gaussians _) := by
  induction k with
  | zero =>
    have variance : 1 - decay = .mk (τ ^ 2) (sq_nonneg τ) := NNReal.eq (by simp [NNReal.coe_sub decay_lt_one.le])
    have scaled := gaussianReal_const_mul ⟨(measurable_pi_apply _).aemeasurable, gaussians_map_eval BranchSite.up⟩ τ
    rw [mul_zero, mul_one] at scaled
    rwa [pow_zero, one_mul, variance]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact hasLaw_gather (measurable_fieldTerm k) ih

theorem hasLaw_partialField (n : ℕ) : HasLaw (partialField n) (gaussianReal 0 (1 - decay ^ n)) (gaussians _) := by
  induction n with
  | zero => simp [hasLaw_dirac_iff, Filter.EventuallyEq, partialField]
  | succ n ih =>
    have independent : IndepFun (fieldTerm 0)
        (fun ω => β * (partialField n (behind ω false) + partialField n (behind ω true))) (gaussians _) := by
      refine indepFun_of_dependsOn _ (s := {BranchSite.up}) (by fun_prop) (by fun_prop)
        (fun ω ω' same => congrArg (τ * ·) (same _ rfl)) (fun ω ω' same => ?_) disjoint_compl_right
      have : behind ω = behind ω' := funext₂ fun b s => same _ (by simp)
      simp only [this]
    have both := independent.hasLaw_fun_add (hasLaw_fieldTerm 0) (hasLaw_gather (measurable_partialField n) ih)
    rw [gaussianReal_conv_gaussianReal, add_zero, pow_zero, one_mul, mul_tsub, mul_one, ← pow_succ',
      tsub_add_tsub_cancel decay_lt_one.le (pow_le_of_le_one zero_le decay_lt_one.le n.succ_ne_zero)] at both
    exact both.congr (.of_forall (partialField_succ n))

theorem ae_hasSum_branchField : ∀ᵐ ω ∂gaussians BranchSite, HasSum (fieldTerm · ω) (branchField ω) := by
  refine (ae_summable_gaussian hasLaw_fieldTerm (q := 0.999) (by norm_num) (by norm_num) fun k => ?_).mono
    fun ω h => h.hasSum
  rw [pow_right_comm, NNReal.coe_mul, NNReal.coe_pow]
  exact (mul_le_of_le_one_right (by positivity) (NNReal.coe_le_one.2 tsub_le_self)).trans
    (pow_le_pow_left₀ decay.coe_nonneg (by norm_num [τ]) k)

/-- The field on an arc is a standard Gaussian. -/
theorem hasLaw_branchField : HasLaw branchField (gaussianReal 0 1) (gaussians _) := by
  refine hasLaw_gaussian_of_tendsto hasLaw_partialField measurable_branchField.aemeasurable
    (ae_hasSum_branchField.mono fun _ h => h.tendsto_sum_nat) ?_
  simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one decay_lt_one).const_sub 1

/-- The recursion (7.2). -/
theorem ae_branchField_eq : ∀ᵐ ω ∂gaussians BranchSite,
    branchField ω = β * (branchField (behind ω false) + branchField (behind ω true)) + τ * ω .up := by
  have each (b : Bool) := ae_gaussians_comp (BranchSite.child_injective b) ae_hasSum_branchField
  filter_upwards [ae_hasSum_branchField, each false, each true] with ω whole left right
  exact (whole.unique (HasSum.zero_add (f := (fieldTerm · ω)) ((left.add right).mul_left β))).trans (add_comm _ _)

/-- What the first `n` terms leave out is a Gaussian of variance `(1 - τ²) ^ n`. -/
theorem hasLaw_remainder (n : ℕ) :
    HasLaw (fun ω => branchField ω - partialField n ω) (gaussianReal 0 (decay ^ n)) (gaussians _) := by
  induction n with
  | zero => simpa [partialField] using hasLaw_branchField
  | succ n ih =>
    rw [pow_succ']
    refine (hasLaw_gather (by fun_prop) ih).congr ?_
    filter_upwards [ae_branchField_eq] with ω recursion
    rw [recursion, partialField_succ]
    ring

/-! ## The field and the labels on the tree -/

@[fun_prop] theorem measurable_idealField (u : Vertex) (i : Fin 3) : Measurable fun Z => idealField Z u i :=
  measurable_branchField.comp (measurable_branchVariables u i)

@[fun_prop] theorem measurable_idealLabels : Measurable idealLabels :=
  Measurable.of_eval fun v => measurable_labelOf.fun_comp (by fun_prop)

/-- Almost surely the recursion (7.2) holds on every arc. -/
theorem ae_idealField_eq : ∀ᵐ Z ∂gaussians Site, ∀ (u : Vertex) (i : Fin 3), idealField Z u i =
    β * (idealField Z (u.step (i + 1)) (i + 1) + idealField Z (u.step (i + 2)) (i + 2)) + τ * Z (.out u i) :=
  ae_all_iff.2 fun u => ae_all_iff.2 fun i => ae_gaussians_comp (BranchSite.place_injective u i) ae_branchField_eq

end Bisection
