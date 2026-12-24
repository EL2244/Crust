import Common.Tools.Subgaussian
import Mathlib
/-! # Means over independent places -/
noncomputable section
namespace Vrf.Math
open Classical Finset Real Common Common.Subgaussian
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {B : ι → Type} (P : ∀ i, PMF (B i))

theorem mean_piecewise (S : Set ι) (F : (∀ i, B i) → ℝ≥0∞) :
    mean (pi P) F = mean (pi P) fun a => mean (pi P) fun b => F (S.piecewise a b) := by
  have : (pi P).bind (fun a => (pi P).map fun b => S.piecewise a b) = pi P := by
    have e (a : ∀ i, B i) : (pi P).map (fun b => S.piecewise a b) = pi fun i => (P i).map fun x => if i ∈ S then a i else x := by
      rw [pi_map]; rfl
    simp_rw [e]
    rw [← pi_bind P fun i y => (P i).map fun x => if i ∈ S then y else x]
    congr 1; funext i
    by_cases h : i ∈ S
    · simp only [h, if_true]; exact (congrArg _ (funext fun y => PMF.map_const _ y)).trans (PMF.bind_pure _)
    · simp only [h, if_false]; exact (congrArg _ (funext fun y => PMF.map_id _)).trans (PMF.bind_const _ _)
  conv_lhs => rw [← this]
  simp
/-- A value that reads the places in `S` through its first argument and the others through its second. -/
theorem mean_split (S : Set ι) (H : (∀ i, B i) → (∀ i, B i) → ℝ≥0∞) (h : ∀ b, DependsOn (H · b) S) (h' : ∀ a, DependsOn (H a) Sᶜ) :
    mean (pi P) (fun g => H g g) = mean (pi P) fun a => mean (pi P) fun b => H a b := by
  rw [mean_piecewise P S]
  congr 1; funext a; congr 1; funext b
  exact (h _ fun i hi => Set.piecewise_eq_of_mem _ _ _ hi).trans (h' _ fun i hi => Set.piecewise_eq_of_notMem _ _ _ hi)
theorem mean_indep {S T : Set ι} {f g : (∀ i, B i) → ℝ≥0∞} (hf : DependsOn f S) (hg : DependsOn g T) (d : Disjoint S T) :
    mean (pi P) (fun x => f x * g x) = mean (pi P) f * mean (pi P) g := by
  rw [mean_split P S (fun a b => f a * g b) (fun b x y h => congrArg (· * g b) (hf h))
    (fun a x y h => congrArg (f a * ·) (hg fun i hi => h i (Set.disjoint_right.1 d hi)))]
  simp_rw [mean_mul, mean_mul_const]
end Vrf.Math
