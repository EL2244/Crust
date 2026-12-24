import SparseSearchToDecision.Estimator.PlugIn
import SparseSearchToDecision.Statistic.Likelihood

/-!
# The part of a component that ignores the key (Section 7.3)

A component `H_S` depends on the key and on the written samples. Its *blind part* `ψ_S` is its mean over the keys, given
the written samples. This is the part that can be predicted without knowledge of the key, and the rest varies with the
key. The target is fixed throughout this file.
-/

noncomputable section
namespace SparseSearchToDecision.Statistic
open Complexity Cryptography Finset Function

variable {ι Z : Type} [Fintype ι] [DecidableEq ι] {n k t : ℕ} {S U : Finset ι}

/-! ## Components and functions of few samples -/

section Components
variable (μ : Law Z) (h : (ι → Z) → ℝ) {g : (ι → Z) → ℝ}

theorem dependsOn_component (S : Finset ι) : DependsOn (component μ h S) S :=
  fun _ _ => EfronStein.component_congr _ _

/-- A component is orthogonal to every function that ignores one of its samples. -/
theorem ex_component_mul_eq_zero (few : DependsOn g U) (ignored : ¬S ⊆ U) :
    ((μ.iid ι).ex fun z => component μ h S z * g z) = 0 := by
  refine (EfronStein.ex_condEx_mul (fun _ => μ) (component μ h S) g few).symm.trans ?_
  simp only [component, EfronStein.condEx_component, ite_eq_right ignored, zero_mul, Law.ex_const]

/-- A function of the samples in `S` sees only the components of the subsets of `S`. -/
theorem ex_mul_eq_sum_component (few : DependsOn g S) :
    ((μ.iid ι).ex fun z => h z * g z) = ∑ I ∈ S.powerset, (μ.iid ι).ex fun z => component μ h (S \ I) z * g z := by
  have within (I : Finset ι) (_ : I ∈ S.powerset) : S \ I ∈ S.powerset := mem_powerset.2 sdiff_subset
  have twice (I : Finset ι) (hI : I ∈ S.powerset) : S \ (S \ I) = I := Finset.sdiff_sdiff_eq_self (mem_powerset.1 hI)
  refine (EfronStein.ex_condEx_mul (fun _ => μ) h g few).symm.trans ?_
  simp only [← EfronStein.sum_powerset_component, sum_mul, Law.ex_sum]
  exact sum_nbij' (S \ ·) (S \ ·) within within twice twice fun I hI => by simp only [twice I hI]

theorem ex_abs_component_le (S : Finset ι) :
    ((μ.iid ι).ex fun z => |component μ h S z|) ≤ (1 + (μ.iid ι).ex fun z => h z ^ 2) / 2 := by
  have jensen : ((μ.iid ι).ex fun z => |component μ h S z|) ^ 2 ≤ weight μ h S :=
    (Law.ex_sq_le _ _).trans_eq (Law.ex_congr _ fun _ => sq_abs _)
  have parseval : weight μ h S ≤ (μ.iid ι).ex fun z => h z ^ 2 :=
    (single_le_sum (fun U _ => EfronStein.weight_nonneg _ h U) (mem_univ S)).trans_eq (EfronStein.parseval _ h)
  linarith [sq_nonneg (((μ.iid ι).ex fun z => |component μ h S z|) - 1)]

end Components

/-! ## Blind parts -/

variable [NeZero n]

/-- The paper's `ψ_S`: the mean of a component over the keys, given the written samples, or zero if these contain a
cover. -/
def blindPart (model : Positions) (P : Predicate k) (t : ℕ) (a : Tuple n k) (h : (ι → Sample n k) → ℝ) (S : Finset ι)
    (z : ι → Sample n k) : ℝ :=
  ind (CoverFree t S a z) * posteriorMean P S (fun x => component (model.sample P x) h S) z

variable {model : Positions} {P : Predicate k} {a : Tuple n k} {h f : (ι → Sample n k) → ℝ}

theorem dependsOn_blindPart : DependsOn (blindPart model P t a h S) S :=
  dependsOn_mul (dependsOn_coverFree t S a)
    (dependsOn_posteriorMean subset_rfl fun x => dependsOn_component (model.sample P x) h S)

/-- Against a function of the written samples, the blind part acts like the component away from covers. -/
theorem ex_mul_blindPart (few : DependsOn f S) :
    (((model.nullSample P n).iid ι).ex fun z => f z * blindPart model P t a h S z) =
      plantedMean model P fun x z => component (model.sample P x) h S z * (ind (CoverFree t S a z) * f z) := by
  rw [plantedMean_mul (fun x => dependsOn_component (model.sample P x) h S)
    (dependsOn_mul (dependsOn_coverFree t S a) few)]
  exact Law.ex_congr _ fun z => by rw [blindPart]; ring

/-- Equation (7.5). The correlation of a blind part with the whole function is its squared norm, plus its correlations
with the components of lower degree. -/
theorem plantedMean_mul_blindPart :
    (plantedMean model P fun _ z => h z * blindPart model P t a h S z) =
      (((model.nullSample P n).iid ι).ex fun z => blindPart model P t a h S z ^ 2) + ∑ I ∈ S.powerset.erase ∅,
        plantedMean model P fun x z => component (model.sample P x) h (S \ I) z * blindPart model P t a h S z := by
  have own : (plantedMean model P fun x z => component (model.sample P x) h S z * blindPart model P t a h S z) =
      ((model.nullSample P n).iid ι).ex fun z => blindPart model P t a h S z ^ 2 := by
    rw [plantedMean_mul (fun x => dependsOn_component (model.sample P x) h S) dependsOn_blindPart]
    exact Law.ex_congr _ fun z => by rw [blindPart, mul_pow, ind_sq]; ring
  calc _ = ∑ I ∈ S.powerset,
          plantedMean model P fun x z => component (model.sample P x) h (S \ I) z * blindPart model P t a h S z :=
        (Law.ex_congr _ fun x => ex_mul_eq_sum_component _ h dependsOn_blindPart).trans (Law.ex_sum _ _ _)
    _ = _ := by rw [← add_sum_erase _ _ (empty_mem_powerset S), sdiff_empty, own]

/-- A blind part is no larger on average than its component. -/
theorem ex_abs_blindPart_le : (((model.nullSample P n).iid ι).ex fun z => |blindPart model P t a h S z|) ≤
    (1 + plantedMean model P fun _ z => h z ^ 2) / 2 := by
  have pointwise (z : ι → Sample n k) :
      |blindPart model P t a h S z| ≤ posteriorMean P S (fun x z => |component (model.sample P x) h S z|) z := by
    rw [blindPart, abs_mul, abs_ind]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ind_le_one _)).trans ((Law.abs_ex_le _ _).trans_eq ?_)
    exact Law.ex_congr _ fun x => by rw [abs_mul, abs_of_nonneg (likelihood_nonneg P S z x)]
  calc _ ≤ _ := Law.ex_mono _ pointwise
    _ = plantedMean model P fun x z => |component (model.sample P x) h S z| :=
        (plantedMean_eq fun x => dependsOn_comp abs (dependsOn_component (model.sample P x) h S)).symm
    _ ≤ (unif (Str n)).ex fun x => (1 + ((model.sample P x).iid ι).ex fun z => h z ^ 2) / 2 :=
        Law.ex_mono _ fun x => ex_abs_component_le _ h S
    _ = _ := by rw [Law.ex_div_const, Law.ex_add, Law.ex_const, plantedMean]

end SparseSearchToDecision.Statistic
