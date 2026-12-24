import Vrf.Qrom.Statement.Until
import Vrf.Qrom.Proof.Hide.Unread
/-! # Until holds -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Function MeasureTheory
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono mean_add
open scoped ENNReal
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type}

theorem tabled_eq {E : Env Z V} (hE : Tabled E all) {p p' : Prog Z V Prop}
    (h : ∀ g, mean (fixed g p) ind = mean (fixed g p') ind) : E.Pr p = E.Pr p' := by
  obtain ⟨M⟩ := hE
  rw [Env.Pr, Env.Pr, ← mean_ind_true, ← mean_ind_true]
  refine congrArg _ ((M.mean _ p ind).trans (.trans (lintegral_congr fun ω => ?_) (M.mean _ p' ind).symm))
  refine (Env.mean_law _ p ind).trans (.trans (congrArg _ (funext fun s => ?_)) (Env.mean_law _ p' ind).symm)
  obtain ⟨g, e⟩ := still_fixed (M.still ω) s
  rw [e, e, mean_map, mean_map]
  exact h g
theorem fixed_noDraw (g : Table V) {p : Prog Z V α} (u : NoDraw p) : ∃ b, fixed g p = .pure b := by
  induction p with
  | ret b => exact ⟨b, rfl⟩
  | draw q k ih => exact u.elim
  | ask x k ih => exact ih _ (u _)
theorem watch_eq (G : Games R V) (a : Q → Bool) (x : Q) (u : G.σ × Prop) : G.watch a x u =
    (if a x then pure False else G.hit u.1 x).bind fun e => (G.host false x u.1).bind fun r => .ret (r.1, r.2, u.2 ∨ e) := by
  unfold Games.watch; split <;> rfl
theorem watch_after (G : Games R V) (a : Q → Bool) (g : Table V) (p : Prog Q R α) (φ : α × G.σ → ℝ≥0∞) {u : G.σ × Prop} (e : u.2) :
    mean (fixed g (p.serve (G.watch a) u)) (fun r => φ (r.1, r.2.1) * ind (¬ r.2.2)) = 0 := by
  induction p generalizing u with
  | ret b => exact (mean_pure ..).trans (by simp [e])
  | draw q k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b e)).trans (mean_const ..))
  | ask x k ih =>
    simp only [Prog.serve, watch_eq, mean_fixed_bind, mean_fixed_ret]
    simp only [fun r s c => ih r (u := (s, u.2 ∨ c)) (.inl e), mean_const]
theorem until_holds : Until := by
  intro Q Z R V G host E a hE nd same G'
  have run {α : Type} (g : Table V) (p : Prog Q R α) (φ : α × G.σ → ℝ≥0∞) (u : G.σ × Prop) :
      mean (fixed g (p.serve (G.watch a) u)) (fun r => φ (r.1, r.2.1) * ind (¬ r.2.2)) =
      mean (fixed g (p.serve (G'.watch a) u)) (fun r => φ (r.1, r.2.1) * ind (¬ r.2.2)) := by
    induction p generalizing u with
    | ret b => rfl
    | draw q k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b u)).trans (mean_bind ..).symm)
    | ask x k ih =>
      have e : G'.host false x u.1 = host x u.1 := rfl
      have e' : G'.hit u.1 x = G.hit u.1 x := rfl
      simp only [Prog.serve, watch_eq, mean_fixed_bind, mean_fixed_ret, e, e']
      by_cases hx : a x
      · simp only [ih, same g x u.1 (.inl hx)]; rfl
      · obtain ⟨c, hc⟩ := fixed_noDraw g (nd u.1 x)
        simp only [if_neg hx, hc, mean_pure]
        by_cases h : c
        · exact ((congrArg _ (funext fun r : R x × G.σ => watch_after G a g (k r.1) φ (u := (r.2, u.2 ∨ c)) (.inr h))).trans (mean_const ..)).trans
            ((congrArg _ (funext fun r : R x × G.σ => watch_after G' a g (k r.1) φ (u := (r.2, u.2 ∨ c)) (.inr h))).trans (mean_const ..)).symm
        · simp only [ih, same g x u.1 (.inr (hc.trans (congrArg _ (eq_false h))))]; rfl
  refine ⟨fun o ε h P => le_of_eq_of_le (tabled_eq hE fun g => ?_) (h P), fun α p => tabled_eq hE fun g => ?_⟩ <;>
    refine (mean_fixed_bind ..).trans (.trans (congrArg _ (funext fun s => ?_)) (mean_fixed_bind ..).symm) <;>
    refine (mean_fixed_bind ..).trans (.trans ?_ (mean_fixed_bind ..).symm)
  · have e (r : Q × G.σ × Prop) : mean (fixed g ((G.hit r.2.1 r.1).bind fun c => .ret (a r.1 ∧ o r.1 ∧ ¬ r.2.2 ∧ c))) ind =
        mean (fixed g (G.hit r.2.1 r.1)) (fun c => ind (a r.1 ∧ o r.1 ∧ c)) * ind (¬ r.2.2) := by
      rw [mul_comm, ← mean_mul]
      simp only [mean_fixed_bind, mean_fixed_ret, ← ind_and]
      exact congrArg _ (funext fun c => ind_congr (by tauto))
    exact (congrArg _ (funext e)).trans ((run g P (fun r => mean (fixed g (G.hit r.2 r.1)) fun c => ind (a r.1 ∧ o r.1 ∧ c)) _).trans
      (congrArg _ (funext e)).symm)
  · have sum (l : PMF (α × G.σ × Prop)) : mean l (fun r => mean (fixed g (.ret r.2.2)) ind) + mean l (fun r => 1 * ind (¬ r.2.2)) = 1 := by
      simp only [← mean_add, mean_fixed_ret, one_mul, ind_add_ind_not, mean_const]
    exact (ENNReal.add_left_inj (mean_ne_top _ fun _ => by simp [ind_le_one])).1
      ((sum _).trans ((sum _).symm.trans (congrArg _ (run g p (fun _ => 1) _).symm)))
end Vrf.Qrom
