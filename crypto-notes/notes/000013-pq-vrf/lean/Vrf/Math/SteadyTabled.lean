import Vrf.Math.SteadyLaws
import Quantum.Puncture.Proof.More
/-! # Mixtures of tables are steady -/
noncomputable section
namespace Vrf.Math
open Classical Common Quantum Quantum.Puncture MeasureTheory
open scoped ENNReal
variable {Q α : Type} {R : Q → Type} {E : Env Q R}

/-- A host that answers all calls from its state, and keeps it, is a fixed function at each state. -/
theorem law_still (h : Still any E.answer) : ∃ g : E.σ → (x : Q) → R x, ∀ (α : Type) (p : Prog Q R α),
    E.law p = E.start.bind fun s => fixed (g s) p := by
  choose g hg using fun s x => h x s rfl
  refine ⟨g, fun α p => congrArg _ (funext fun s => ?_)⟩
  induction p with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg q.bind (funext ih))
  | ask x k ih => rw [lawWith, hg, PMF.pure_bind]; exact ih _
theorem mean_le_of_fixed (hE : Tabled E any) {f f' : Env Q R → ℝ≥0∞} (m : IsMean f) (m' : IsMean f')
    (h : ∀ g, f (.fixed g) ≤ f' (.fixed g)) : f E ≤ f' E := by
  obtain ⟨N⟩ := hE
  rw [m.mix N, m'.mix N]
  refine lintegral_mono fun ω => ?_
  obtain ⟨g, hg⟩ := law_still (N.still ω)
  obtain ⟨_, p, φ, e⟩ := m; obtain ⟨_, p', φ', e'⟩ := m'
  simp only [e, e', Env.law_fixed] at h ⊢
  rw [hg, hg, avg_bind, avg_bind]
  exact ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h _) _
theorem steady_of_tabled (hE : Tabled E any) : Steady E := by
  intro ι _ p a c hc
  let F (a : ι → ℝ) (c : ℝ) (E : Env Q R) : ℝ≥0∞ := ∑ i, .ofReal (a i) * E.law (p i) True + .ofReal c
  have one (i) : IsMean fun E : Env Q R => E.law (p i) True := ⟨_, p i, fun w => if w = True then 1 else 0, fun E => by
    rw [avg, tsum_eq_single True fun _ h => by rw [if_neg h, mul_zero], if_pos rfl, mul_one]⟩
  have m (a c) : IsMean (F a c) := (IsMean.sum _ fun i => (one i).mul _).add ⟨_, .ret (), fun _ => .ofReal c, fun E => by
    simp only [avg, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]⟩
  have fin (a c E) : F a c E ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun _ _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _), ENNReal.ofReal_ne_top⟩
  have real (a c E) : (F a c E).toReal = ∑ i, max (a i) 0 * E.Pr (p i) + max c 0 := by
    rw [ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
      ENNReal.ofReal_ne_top, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal', Env.Pr]
  have key (E : Env Q R) : F a (-c) E ≤ F (-a) c E ↔ ∑ i, a i * E.Pr (p i) ≤ c := by
    rw [← ENNReal.toReal_le_toReal (fin _ _ _) (fin _ _ _), real, real]
    have e : ∑ i, a i * E.Pr (p i) = ∑ i, max (a i) 0 * E.Pr (p i) - ∑ i, max ((-a) i) 0 * E.Pr (p i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
    have := max_zero_sub_max_neg_zero_eq_self c
    constructor <;> intro <;> linarith
  exact (key E).1 (mean_le_of_fixed hE (m ..) (m ..) fun g => (key _).2 (hc g))
end Vrf.Math
