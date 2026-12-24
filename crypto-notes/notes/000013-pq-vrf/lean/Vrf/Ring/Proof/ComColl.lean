import Vrf.Ring.Statement.Function
import Vrf.Math.Ideal.Proof.Beside
/-! # The committing game as a mean, and collisions beat every labeller -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal
open scoped ENNReal
variable {W : Ideal.World} {K A V α : Type} {F : Fn W K A V}

/-- The host of the committing game on fixed tables. -/
def comRun (L : Labeller F) (ω : W.Ω) : (c : W.Z ⊕ A × V) → Seen W K A V → PMF (Two W.R (fun _ => Unit) c × Seen W K A V)
  | .inl z, s => .pure (W.g ω z, (z :: s.1, s.2))
  | .inr p, s => .pure ((), L.present ω p s)
/-- The attacker's list wins against the labels. -/
def Wins (F : Fn W K A V) (ω : W.Ω) (l : List ((A × V) × K)) (lab : A × V → Option (Option K)) : Prop :=
  ∃ c ∈ l, (F c.2 c.1.1).val ω = c.1.2 ∧ ∃ u, lab c.1 = some u ∧ u ≠ some c.2

theorem com_eq (L : Labeller F) (B : ComAdv W K A V) : com L B =
    (mean W.μ fun ω => mean (lawWith (comRun L ω) B ([], fun _ => none)) fun r => ind (Wins F ω r.1 r.2.2)).toReal := by
  rw [com, Ideal.World.pr_eq_mean]
  congr 2; funext ω
  have e : (fun x s => fixed (W.g ω) (comHost L ω x s)) = comRun L ω := by funext x s; cases x <;> rfl
  rw [← e, ← fixed_serve]
  exact (congrArg (mean · ind) (fixed_map (W.g ω) _ _)).trans (mean_map _ _ _)

theorem le_mean_up (L : Labeller F) (ω : W.Ω) (p : Prog W.Z W.R α) (s : Seen W K A V) {ψ : α → ℝ≥0∞}
    {φ : α × Seen W K A V → ℝ≥0∞} (h : ∀ a s, ψ a ≤ φ (a, s)) :
    mean (fixed (W.g ω) p) ψ ≤ mean (lawWith (comRun L ω) (up p) s) φ := by
  induction p generalizing s with
  | ret a => simpa only [fixed, up, Prog.via, lawWith, mean_pure] using h a s
  | draw l k ih => exact (mean_bind ..).le.trans ((mean_mono _ fun b _ => ih b s).trans (mean_bind ..).ge)
  | ask x k ih => exact (ih _ _).trans (le_trans (by exact le_rfl) ((mean_bind ..).trans (mean_pure ..)).ge)

theorem present_isSome (L : Labeller F) (ω : W.Ω) (p : A × V) (s : Seen W K A V) : ∃ u, (L.present ω p s).2 p = some u := by
  unfold Labeller.present
  split
  · rename_i h; exact Option.isSome_iff_exists.1 h
  · exact ⟨_, update_self ..⟩

theorem collLeCom : CollLeCom := fun W K A V F L B => by
  rw [com_eq, coll, Ideal.World.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun ω _ => ?_)
  refine ((congrArg (mean · ind) (fixed_map (W.g ω) _ _)).trans (mean_map _ _ _)).le.trans ?_
  refine .trans (le_mean_up L ω B _ fun r s => ?_) (mean_lawWith_seq ..).ge
  by_cases h : ∃ a k k', r = some (a, k, k') ∧ k ≠ k' ∧ (F k a).val ω = (F k' a).val ω
  swap
  · rw [ind_neg h]; exact zero_le
  rw [ind_pos h]
  obtain ⟨a, k, k', rfl, hk, hv⟩ := h
  refine .trans ?_ (mean_lawWith_seq ..).ge
  refine .trans ?_ (le_mean_up L ω (F k a).prog _ (ψ := fun v => ind (v = (F k a).val ω)) fun v s => ?_)
  · rw [(F k a).runs, mean_pure, ind_pos rfl]
  · refine .trans ?_ (mean_lawWith_call_seq ..).ge
    simp only [comRun, mean_pure, mean_lawWith_pure]
    refine ind_mono ?_
    rintro rfl
    obtain ⟨u, hu⟩ := present_isSome L ω (a, (F k a).val ω) s
    by_cases e : u = some k
    · exact ⟨(_, k'), by simp, hv.symm, u, hu, by simpa [e] using hk⟩
    · exact ⟨(_, k), by simp, rfl, u, hu, e⟩
end Vrf.Ring
