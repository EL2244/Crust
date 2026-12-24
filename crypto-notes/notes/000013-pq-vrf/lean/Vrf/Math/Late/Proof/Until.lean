import Vrf.Math.Late.Statement
import Common.Tools.Hybrid
/-! # Hosts that agree until a bad state -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
variable {Q α σ σ' : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')}

/-- If each step of h' into a good state lies below the step of h, so does the run. -/
theorem below (f : σ' → σ) {Inv bad : σ' → Prop} (keep : ∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2 ∧ (bad s → bad r.2))
    (le : ∀ x s, Inv s → ¬ bad s → ∀ ψ : R x × σ → ℝ≥0∞,
      mean (h' x s) (fun r => ψ (r.1, f r.2) * ind (¬ bad r.2)) ≤ mean (h x (f s)) ψ)
    (p : Prog Q R α) (φ : α × σ → ℝ≥0∞) (s : σ') (i : Inv s) :
    mean (lawWith h' p s) (fun r => φ (r.1, f r.2) * ind (¬ bad r.2)) ≤ mean (lawWith h p (f s)) φ := by
  have dead (p : Prog Q R α) s (i : Inv s) (b : bad s) :
      mean (lawWith h' p s) (fun r => φ (r.1, f r.2) * ind (¬ bad r.2)) = 0 :=
    nonpos_iff_eq_zero.1 (mean_le _ fun r hr => by
      rw [ind_neg (not_not.2 (lawWith_inv (Inv := fun s => Inv s ∧ bad s)
        (fun x s i r hr => ⟨(keep x s i.1 r hr).1, (keep x s i.1 r hr).2 i.2⟩) p ⟨i, b⟩ r hr).2), mul_zero])
  induction p generalizing s with
  | ret a => simpa only [lawWith_ret, mean_pure] using mul_le_of_le_one_right' (ind_le_one _)
  | draw d k ih => simp only [lawWith_draw, mean_bind]; exact mean_mono _ fun b _ => ih b s i
  | ask x k ih =>
    by_cases b : bad s
    · rw [dead _ s i b]; exact zero_le
    simp only [lawWith_ask, mean_bind]
    refine le_trans (mean_mono _ fun r hr => ?_) (le x s i b fun r => mean (lawWith h (k r.1) r.2) φ)
    by_cases b' : bad r.2
    · rw [dead _ _ (keep x s i r hr).1 b']; exact zero_le
    · rw [ind_pos b', mul_one]; exact ih r.1 r.2 (keep x s i r hr).1

theorem Proof.until' : Until := by
  intro Q α σ σ' R h h' f Inv bad p φ s i keep same one
  refine ⟨below f keep (fun x s i b ψ => ?_) p φ s i, ?_⟩
  · rw [← same x s i b, mean_map]
    exact mean_mono _ fun r _ => mul_le_of_le_one_right' (ind_le_one _)
  induction p generalizing s with
  | ret a =>
    simp only [lawWith_ret, mean_pure]
    by_cases b : bad s
    · rw [ind_pos b]; exact (one _).trans le_add_self
    · simp [ind_pos b]
  | draw d k ih => simp only [lawWith_draw, mean_bind, ← mean_add]; exact mean_mono _ fun b _ => (ih b s i).trans_eq (mean_add ..).symm
  | ask x k ih =>
    by_cases b : bad s
    · refine ((mean_le_one _ one).trans (le_mean _ fun r hr => ?_)).trans le_add_self
      rw [ind_pos (lawWith_inv (Inv := fun s => Inv s ∧ bad s)
        (fun x s i r hr => ⟨(keep x s i.1 r hr).1, (keep x s i.1 r hr).2 i.2⟩) _ ⟨i, b⟩ r hr).2]
    simp only [lawWith_ask, mean_bind, ← mean_add, ← same x s i b, mean_map]
    exact mean_mono _ fun r hr => (ih r.1 r.2 (keep x s i r hr).1).trans_eq (mean_add ..).symm

/-- Hosts that agree through a map of states, on states that keep an invariant. -/
theorem through (f : σ' → σ) {Inv : σ' → Prop} (keep : ∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2)
    (same : ∀ x s, Inv s → ∀ ψ : R x × σ → ℝ≥0∞, mean (h' x s) (fun r => ψ (r.1, f r.2)) = mean (h x (f s)) ψ)
    (p : Prog Q R α) (φ : α × σ → ℝ≥0∞) (s : σ') (i : Inv s) :
    mean (lawWith h' p s) (fun r => φ (r.1, f r.2)) = mean (lawWith h p (f s)) φ := by
  induction p generalizing s with
  | ret a => simp only [lawWith_ret, mean_pure]
  | draw d k ih => simp only [lawWith_draw, mean_bind, fun b => ih b s i]
  | ask x k ih =>
    simp only [lawWith_ask, mean_bind]
    exact (mean_congr _ fun r hr => ih r.1 r.2 (keep x s i r hr)).trans
      (same x s i fun r => mean (lawWith h (k r.1) r.2) φ)
end Vrf.Late
