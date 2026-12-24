import SparseSearchToDecision.Estimator.PlugIn

/-!
# The total error of the plug-in estimators (Lemma 5.5)

The variance of a single estimator can be much larger than the square of its mean. But the weighted sum of all the
variances is known exactly: replacing fresh samples by lists of length `K` has the same effect on the noise stability as
raising `β` to `β + (1 + β) / K`.

The paper expands the estimators into orthogonal terms. Here the identity is checked for one input, where it only says
that an average of `K` samples has `1 / K` of their variance. It then carries over to many inputs, because the noise
stability is a quadratic form in `h` that is a product over the inputs.
-/

noncomputable section
namespace SparseSearchToDecision
open Finset Function

variable {ι K Z : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K]

namespace PlugIn

/-! ## One input -/

/-- Two functions of one input, each split into its mean and the rest. This pairs the two means, and pairs the two rests
at the point `z` with the weight `β`. -/
def pairing (β : ℝ) (ν : Law Z) (z : Z) (f g : Z → ℝ) : ℝ :=
  β * ((f z - ν.ex f) * (g z - ν.ex g)) + ν.ex f * ν.ex g

/-- Averaging over a list divides covariances by its length. -/
theorem ex_average_mul_average (μ : Law Z) (f g : Z → ℝ) :
    ((μ.iid K).ex fun w => (law w).ex f * (law w).ex g) = μ.ex f * μ.ex g + μ.covariance f g / Fintype.card K := by
  classical
  have members (j l : K) :
      ((μ.iid K).ex fun w => f (w j) * g (w l)) = μ.ex f * μ.ex g + μ.covariance f g * ind (l = j) := by
    obtain rfl | distinct := eq_or_ne l j
    · rw [Law.ex_pi_apply (fun _ : K => μ) l fun z => f z * g z, Law.covariance_eq, ind_pos rfl]
      ring
    · have unchanged (w : K → Z) (z : Z) : update w j z l = w l := update_of_ne distinct _ _
      rw [Law.ex_pi_update _ j, ind_neg distinct, mul_zero, add_zero, ← Law.ex_pi_apply (fun _ : K => μ) l g]
      simp only [update_self, unchanged, Law.ex_mul_const, Law.ex_const_mul]
  calc _ = (μ.iid K).ex fun w => (unif K).ex fun j => (unif K).ex fun l => f (w j) * g (w l) := by
        simp only [ex_law, Law.ex_const_mul, Law.ex_mul_const]
    _ = (unif K).ex fun j => (unif K).ex fun l => (μ.iid K).ex fun w => f (w j) * g (w l) :=
        (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun j => Law.ex_comm _ _ _)
    _ = _ := by
        simp only [members, Law.ex_add, Law.ex_const, Law.ex_const_mul, ex_ind, pr_unif_eq, mul_one_div]

/-- Lemma 5.5 for one input. -/
theorem ex_pairing (μ : Law Z) (β : ℝ) (f g : Z → ℝ) :
    (μ.ex fun z => (μ.iid K).ex fun w => pairing β (law w) z f g) =
      μ.ex fun z => pairing (β + (1 + β) / Fintype.card K) μ z f g := by
  have unbiased (φ : Z → ℝ) : ((μ.iid K).ex fun w => (law w).ex φ) = μ.ex φ :=
    congrArg (·.ex φ) (list_bind_pick (K := K) μ)
  have over_list (z : Z) : ((μ.iid K).ex fun w => pairing β (law w) z f g) =
      pairing β μ z f g + (1 + β) / Fintype.card K * μ.covariance f g := by
    have expand (ν : Law Z) : pairing β ν z f g =
        β * f z * g z - β * f z * ν.ex g - β * g z * ν.ex f + (1 + β) * (ν.ex f * ν.ex g) := by
      rw [pairing]
      ring
    simp only [expand, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, unbiased, ex_average_mul_average]
    ring
  have over_point (γ : ℝ) : (μ.ex fun z => pairing γ μ z f g) = γ * μ.covariance f g + μ.ex f * μ.ex g := by
    simp only [pairing, Law.covariance, Law.ex_add, Law.ex_const_mul, Law.ex_const]
  simp only [over_list, Law.ex_add, Law.ex_const, over_point]
  ring

/-! ## The noise stability is a product over the inputs -/

theorem condEx_prod (ν : ι → Law Z) (f : ι → Z → ℝ) (T : Finset ι) (z : ι → Z) :
    EfronStein.condEx ν (fun y => ∏ i, f i (y i)) T z = (∏ i ∈ T, f i (z i)) * ∏ i ∈ Tᶜ, (ν i).ex (f i) := by
  rw [← Law.ex_pi_prod_finset, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun y => (prod_mul_prod_compl T _).symm.trans (congrArg₂ _ ?_ ?_)
  · exact prod_congr rfl fun i hi => by rw [piecewise_eq_of_mem _ _ _ hi]
  · exact prod_congr rfl fun i hi => by rw [piecewise_eq_of_notMem _ _ _ (mem_compl.1 hi)]

/-- A component of a product is a product: of the rests at the inputs in `S`, and of the means at the others. -/
theorem component_prod (ν : ι → Law Z) (f : ι → Z → ℝ) (S : Finset ι) (z : ι → Z) :
    EfronStein.component ν (fun y => ∏ i, f i (y i)) S z =
      (∏ i ∈ S, (f i (z i) - (ν i).ex (f i))) * ∏ i ∈ Sᶜ, (ν i).ex (f i) := by
  simp only [EfronStein.component, EfronStein.altSum, condEx_prod, sub_eq_add_neg, prod_add, prod_neg, sum_mul]
  refine sum_congr rfl fun T hT => ?_
  have sub := mem_powerset.1 hT
  have between : Tᶜ \ Sᶜ = S \ T := by ext; simp [and_comm]
  have sign : (-1 : ℝ) ^ (#S + #T) = (-1) ^ #(S \ T) := by
    rw [← card_sdiff_add_card_eq_card sub, add_assoc, pow_add, Even.neg_one_pow ⟨#T, rfl⟩, mul_one]
  rw [← prod_sdiff (compl_subset_compl.2 sub), between, sign]
  ring

/-- For two products, the weighted sum over all components splits into one pairing for each input. -/
theorem sum_component_prod_mul (β : ℝ) (ν : ι → Law Z) (z : ι → Z) (f g : ι → Z → ℝ) :
    ∑ S : Finset ι, β ^ #S * (EfronStein.component ν (fun y => ∏ i, f i (y i)) S z *
      EfronStein.component ν (fun y => ∏ i, g i (y i)) S z) = ∏ i, pairing β (ν i) (z i) (f i) (g i) := by
  simp only [pairing, Fintype.prod_add, component_prod, prod_mul_distrib, prod_const]
  exact sum_congr rfl fun S _ => by ring

/-- Any `h` is a combination of the indicators of points, and these are products. -/
theorem sum_component_sq [Fintype Z] (β : ℝ) (ν : ι → Law Z) (z : ι → Z) (h : (ι → Z) → ℝ) :
    ∑ S : Finset ι, β ^ #S * EfronStein.component ν h S z ^ 2 = ∑ y, ∑ y', h y * h y' *
      ∏ i, pairing β (ν i) (z i) (fun s => ind (s = y i)) fun s => ind (s = y' i) := by
  classical
  have points : (fun x : ι → Z => ∑ y, h y * ∏ i, ind (x i = y i)) = h :=
    funext fun x => by simp [ind_eq_ite, prod_boole, ← funext_iff]
  have square (S : Finset ι) : β ^ #S * EfronStein.component ν h S z ^ 2 = ∑ y, ∑ y', h y * h y' *
      (β ^ #S * (EfronStein.component ν (fun x => ∏ i, ind (x i = y i)) S z *
        EfronStein.component ν (fun x => ∏ i, ind (x i = y' i)) S z)) := by
    conv_lhs => rw [← points, EfronStein.component_sum, sq, sum_mul_sum]
    simp only [EfronStein.component_const_mul, mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by ring
  simp only [square]
  refine sum_comm.trans (sum_congr rfl fun y _ => sum_comm.trans (sum_congr rfl fun y' _ => ?_))
  rw [← mul_sum, sum_component_prod_mul β ν z (fun i s => ind (s = y i)) fun i s => ind (s = y' i)]

/-! ## Many inputs -/

omit [DecidableEq ι] in
/-- The inputs and their lists are independent, so the identity for one input multiplies. -/
theorem ex_prod_pairing (μ : Law Z) (β : ℝ) (f g : ι → Z → ℝ) :
    ((μ.iid ι).ex fun z => (lists μ ι K).ex fun W => ∏ i, pairing β (law (W i)) (z i) (f i) (g i)) =
      (μ.iid ι).ex fun z => ∏ i, pairing (β + (1 + β) / Fintype.card K) μ (z i) (f i) (g i) :=
  calc _ = (μ.iid ι).ex fun z => ∏ i, (μ.iid K).ex fun w => pairing β (law w) (z i) (f i) (g i) :=
        Law.ex_congr _ fun z => Law.ex_pi_prod _ fun i (w : K → Z) => pairing β (law w) (z i) (f i) (g i)
    _ = ∏ i, μ.ex fun s => (μ.iid K).ex fun w => pairing β (law w) s (f i) (g i) :=
        Law.ex_pi_prod _ fun i s => (μ.iid K).ex fun w => pairing β (law w) s (f i) (g i)
    _ = ∏ i, μ.ex fun s => pairing (β + (1 + β) / Fintype.card K) μ s (f i) (g i) :=
        prod_congr rfl fun i _ => ex_pairing μ β (f i) (g i)
    _ = _ := (Law.ex_pi_prod _ fun i s => pairing (β + (1 + β) / Fintype.card K) μ s (f i) (g i)).symm

/-- The second moments of the estimators add up to the noise stability at `β + (1 + β) / K`. -/
theorem sum_second_moments [Fintype Z] (μ : Law Z) (h : (ι → Z) → ℝ) (β : ℝ) :
    ∑ S : Finset ι, β ^ #S * ((μ.iid ι).ex fun z => (lists μ ι K).ex fun W => plugIn h S z W ^ 2) =
      stability μ h (β + (1 + β) / Fintype.card K) :=
  calc _ = (μ.iid ι).ex fun z => (lists μ ι K).ex fun W => ∑ S : Finset ι, β ^ #S * plugIn h S z W ^ 2 := by
        simp only [Law.ex_sum, Law.ex_const_mul]
    _ = (μ.iid ι).ex fun z => ∑ S : Finset ι, (β + (1 + β) / Fintype.card K) ^ #S * component μ h S z ^ 2 := by
        simp only [plugIn, component, sum_component_sq]
        simp only [Law.ex_sum, Law.ex_const_mul, ex_prod_pairing]
    _ = _ := by simp only [stability, EfronStein.weight, Law.ex_sum, Law.ex_const_mul]

end PlugIn

variable [Finite Z]

/-- **Lemma 5.5.** The variances of the estimators add up to the growth of `Φ` under a small increase of `β`. -/
theorem sum_variance_plugIn (μ : Law Z) (h : (ι → Z) → ℝ) (β : ℝ) :
    ∑ S : Finset ι, β ^ #S * ((μ.iid ι).ex fun z => (lists μ ι K).variance (plugIn h S z)) =
      stability μ h (β + (1 + β) / Fintype.card K) - stability μ h β := by
  have := Fintype.ofFinite Z
  simp only [Law.variance_eq, ex_plugIn, Law.ex_sub, mul_sub, sum_sub_distrib]
  rw [PlugIn.sum_second_moments]
  rfl

end SparseSearchToDecision
