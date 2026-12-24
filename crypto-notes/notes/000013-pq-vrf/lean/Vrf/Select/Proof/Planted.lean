import Vrf.Select.Proof.Tuples
import Vrf.Select.Proof.Base
/-! # A planted preimage, from a start that does not depend on the answer at the point -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X B Y α : Type} {V : X → Type} [Fintype X] [∀ x, Fintype (V x)] [Fintype B] (ν : (x : X) → PMF (V x))
set_option linter.unusedSectionVars false
attribute [local irreducible] nsq tables

theorem avg_plant (x : X) (L : Table V → Vec B →ₗ[ℂ] Vec B) (c : Table V → Vec B) (F : V x → Table V → ℝ≥0∞)
    (hF : ∀ v g u, F v (update g x u) = F v g) : ∑ g, tables ν g * (F (g x) g * nsq (L g (avg ν x c g))) ≤
      ∑ g, tables ν g * ∑ v, ν x v * (F v g * nsq (L (update g x v) (c g))) := by
  rw [redraw ν x]
  conv_rhs => rw [redraw ν x]
  refine Finset.sum_le_sum fun g _ => mul_le_mul_right ?_ _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [update_self, update_idem, hF, avg_update]
  simp only [avg_apply, map_sum, map_smul]
  refine (mul_le_mul_right (mul_le_mul_right (nsq_avg ν x _) _) _).trans (le_of_eq ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring
theorem mix_single (g : Table V) (Ψ : Table V → Vec B) : mix (Pi.single g 1) Ψ = Ψ g := by simp [mix_apply, Pi.single_apply]
theorem weighted_fin_le (T : Skel X α) (P : T.Ops V B) (ok : T.Ok P) (G : Table V → ℝ≥0∞) (c : Table V → Vec B) :
    ∑' π, ∑ g, G g * nsq (T.fin P g π (c g)) ≤ ∑ g, G g * nsq (c g) := by
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact Finset.sum_le_sum fun g _ => by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (T.fin_le P ok g _) _
/-- A path names one point x at most, and wins if the answer there reads y. -/
theorem plant (T : Skel X α) (P : T.Ops V B) {q d h} (c : T.Caps q d h) (ok : T.Ok P) (χ : Table V → Vec B)
    (G : Table V → ℝ≥0∞) (u : T.Path → X → Prop) (one : ∀ π x x', u π x → u π x' → x = x') (fits : X → Prop)
    (hu : ∀ π x, u π x → fits x ∧ ∀ g v, G (update g x v) = G g) (read : (x : X) → V x → Y) (y : Y) {μ : ℝ≥0∞} (top : μ ≠ ⊤)
    (zero : μ ≠ 0) (le : ∀ x, fits x → (ν x).map (read x) y ≤ μ) :
    ∑' π, ∑ x, ∑ g, tables ν g * (G g * ind (u π x) * ind (read x (g x) = y) * nsq (T.fin P g π (avg ν x χ g))) ≤
      μ * wk q d h * ∑ g, tables ν g * (G g * nsq (χ g)) := by
  have K := step T P c ok χ false (amp ν fits read μ y) (amp_sum ν le) (fun g => Pi.single g 1)
    (fun π g x => tables ν g * G g * ind (u π x)) (fun _ g => tables ν g * G g)
    (fun π g x => mul_le_of_le_one_right' (Common.ind_le_one _))
    (fun π g => by
      simp only [mul_assoc, ← Finset.mul_sum, Bool.false_eq_true, if_false, one_mul]
      exact mul_le_mul_right (mul_le_of_le_one_right' ((Finset.sum_le_sum fun x _ =>
        mul_le_of_le_one_right' (Common.ind_le_one _)).trans (sum_ind_le_one (one π)))) _)
    (K := ∑ g, tables ν g * G g * nsq (χ g))
    (by simpa only [mix_single, tsum_fintype] using weighted_fin_le T P ok _ χ)
    fun m => by
      simpa only [mix_single, tsum_fintype, nsq_lift] using
        weighted_fin_le T _ (T.name_ok (D := d) (m := m) (amp_sum ν le) P ∅ c ok) (fun g => tables ν g * G g) fun g => lift (χ g)
  simp only [mix_single, tsum_fintype, Bool.false_eq_true, if_false, sub_zero, one_mul, mul_assoc] at K
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right K _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun π => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Table V))), Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases k : u π x
  swap; · simp [ind, k]
  refine (avg_plant ν x (fun g => T.fin P g π) χ (fun v g => G g * ind (u π x) * ind (read x v = y))
    fun v g w => by rw [(hu π x k).2]).trans (le_of_eq ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ => ?_
  rw [amp_sq ν v (le x), ← ENNReal.mul_div_cancel zero top (b := ν x v), ind_and, show ind (fits x) = 1 from if_pos (hu π x k).1]
  rw [ENNReal.mul_div_cancel zero top]
  have : ν x v = μ * (ν x v / μ) := (ENNReal.mul_div_cancel zero top).symm
  conv_lhs => rw [this]
  ring
end Vrf.Select
