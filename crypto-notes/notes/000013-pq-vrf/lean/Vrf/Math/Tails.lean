import Common.Tools.LatticeSum
import Common.Tools.Subgaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Vrf.Core.Statement.Work
/-! # Independent draws, union bounds and Chernoff's bound, for the chance of an event as a real number -/
noncomputable section
namespace Vrf.Math
open Classical Finset Common Real
open scoped ENNReal
variable {ι α β : Type} [Fintype ι]

theorem indep_eq_pi (p : ι → PMF β) : indep p = Subgaussian.pi p := by
  ext x; rw [indep_apply, Subgaussian.pi_apply]
theorem mem_support_indep {p : ι → PMF β} {x : ι → β} : x ∈ (indep p).support ↔ ∀ i, x i ∈ (p i).support := by
  simp [PMF.mem_support_iff, indep_apply, prod_ne_zero_iff]
theorem mean_indep_prod (p : ι → PMF β) (g : ι → β → ℝ≥0∞) :
    mean (indep p) (fun x => ∏ i, g i (x i)) = ∏ i, mean (p i) (g i) := by
  rw [indep_eq_pi]; exact Subgaussian.mean_pi_prod p g
theorem unif_eq_indep [DecidableEq ι] [Fintype β] [Nonempty β] : unif (ι → β) = indep fun _ => unif β := by
  ext x; simp [indep_apply, ENNReal.inv_pow]
theorem indep_map {γ : Type} (p : ι → PMF β) (f : ι → β → γ) :
    indep (fun i => (p i).map (f i)) = (indep p).map fun x i => f i (x i) := by
  rw [indep_eq_pi, indep_eq_pi]; exact Subgaussian.pi_map p f
/-- One coordinate of independent draws has its own law. -/
theorem mean_indep_one (p : ι → PMF β) (i : ι) (g : β → ℝ≥0∞) : mean (indep p) (fun x => g (x i)) = mean (p i) g := by
  have := Subgaussian.mean_pi_apart p i g (fun _ => 1) (fun _ _ => rfl)
  simpa [indep_eq_pi, mean_const] using this
/-- A product over distinct coordinates. -/
theorem mean_indep_prod_inj {κ : Type} [Fintype κ] (p : ι → PMF β) {e : κ → ι} (he : Function.Injective e)
    (g : κ → β → ℝ≥0∞) : mean (indep p) (fun x => ∏ k, g k (x (e k))) = ∏ k, mean (p (e k)) (g k) := by
  let G : ι → β → ℝ≥0∞ := fun i b => ∏ k with e k = i, g k b
  have h1 : ∀ x : ι → β, ∏ k, g k (x (e k)) = ∏ i, G i (x i) := fun x => by
    rw [← prod_fiberwise univ e]
    exact prod_congr rfl fun i _ => prod_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
  simp only [h1]
  rw [mean_indep_prod, ← prod_fiberwise univ e]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := h
    have : (univ.filter fun k' => e k' = e k) = {k} := by ext k'; simp [he.eq_iff]
    simp [G, this]
  · have : (univ.filter fun k' => e k' = i) = ∅ := by simpa using h
    simp [G, this, mean_const]

theorem mass_eq (p : PMF α) (E : α → Prop) : Core.mass p {a | E a} = (mean p fun a => ind (E a)).toReal := by
  rw [mean_ind]; rfl
theorem mass_le {p : PMF α} {E : α → Prop} {e : ℝ} (he : 0 ≤ e) (h : (mean p fun a => ind (E a)) ≤ .ofReal e) :
    Core.mass p {a | E a} ≤ e := by
  rw [mass_eq]; exact ENNReal.toReal_le_of_le_ofReal he h
theorem le_mass {p : PMF α} {E : α → Prop} {e : ℝ} (h : .ofReal e ≤ mean p fun a => ind (E a)) :
    e ≤ Core.mass p {a | E a} := by
  rw [mass_eq]; exact (ENNReal.ofReal_le_iff_le_toReal (mean_ind_ne_top _ _)).1 h
/-- Chernoff's bound, from a bound M on the mean of exp (t·f). -/
theorem chernoff (p : PMF α) (f : α → ℝ) {t M : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (h : (mean p fun a => .ofReal (exp (t * f a))) ≤ .ofReal M) :
    (mean p fun a => ind (T ≤ f a)) ≤ .ofReal (exp (-(t * T)) * M) := by
  rw [ENNReal.ofReal_mul (exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← mean_mul]
  refine mean_mono p fun a _ => ?_
  by_cases hx : T ≤ f a
  · rw [ind_pos hx, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal]
    exact one_le_exp (by nlinarith)
  · rw [ind_neg hx]; exact zero_le
theorem exp_neg_le_two_pow {x : ℝ} {k : ℕ} (h : k * 0.6931471808 ≤ x) : exp (-x) ≤ 1 / 2 ^ k := by
  rw [exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul]
  exact exp_le_exp.2 (le_trans (mul_le_mul_of_nonneg_left log_two_lt_d9.le k.cast_nonneg) h)
end Vrf.Math
