import Vrf.Qrom.Statement.Hide
import Quantum.Lift.Proof.Mixture
import Common.Tools.Law
/-! # Mixtures of tables, and secrets that the second game does not read -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Function MeasureTheory
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono
open scoped ENNReal
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

theorem stillTabled : StillTabled := fun _ _ E _ hs =>
  ⟨{ Ω := Unit, μ := Measure.dirac (), part := fun _ => E, still := fun _ => hs, mean := fun _ _ _ => by simp }⟩
/-- A host that is still at every call is a fixed table in each state. -/
theorem still_fixed {h : (z : Z) → σ → PMF (V z × σ)} (hs : Still all h) (s : σ) :
    ∃ g : Table V, ∀ (α : Type) (p : Prog Z V α), lawWith h p s = (fixed g p).map (·, s) := by
  choose g hg using fun z => hs z s rfl
  refine ⟨g, fun α p => ?_⟩
  induction p with
  | ret a => simp only [lawWith, fixed, PMF.pure_map]
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => rw [lawWith, hg, PMF.pure_bind]; exact ih _
/-- A bound on each table holds in a mixture of tables. -/
theorem tabled_le {E : Env Z V} (hE : Tabled E all) (p : Prog Z V α) (φ : α → ℝ≥0∞) {c : ℝ≥0∞}
    (h : ∀ g, mean (fixed g p) φ ≤ c) : mean (E.law p) φ ≤ c := by
  obtain ⟨M⟩ := hE
  refine (M.mean α p φ).trans_le ((lintegral_mono fun ω => ?_).trans (by simp : ∫⁻ _, c ∂M.μ ≤ c))
  refine (Env.mean_law _ p φ).trans_le (mean_le _ fun s _ => ?_)
  obtain ⟨g, e⟩ := still_fixed (M.still ω) s
  rw [e, mean_map]
  exact h g
theorem mean_fixed_bind (g : Table V) (p : Prog Z V α) (f : α → Prog Z V β) (φ : β → ℝ≥0∞) :
    mean (fixed g (p.bind f)) φ = mean (fixed g p) fun a => mean (fixed g (f a)) φ := by
  induction p with
  | ret a => exact (mean_pure a fun a => mean (fixed g (f a)) φ).symm
  | draw q k ih => exact (mean_bind ..).trans ((congrArg _ (funext ih)).trans (mean_bind ..).symm)
  | ask x k ih => exact ih _
theorem mean_fixed_ret (g : Table V) (a : α) (φ : α → ℝ≥0∞) : mean (fixed g (.ret a)) φ = φ a := mean_pure a φ
/-- On a fixed table the watch changes neither outputs nor states. -/
theorem mean_watch (G : Games R V) (a : Q → Bool) (g : Table V) (p : Prog Q R α) (u : G.σ × Prop) (φ : α × G.σ → ℝ≥0∞) :
    mean (fixed g (p.serve (G.watch a) u)) (fun r => φ (r.1, r.2.1)) =
      mean (fixed g (p.serve (G.host false) u.1)) φ := by
  induction p generalizing u with
  | ret b => exact (mean_pure ..).trans (mean_pure (b, u.1) φ).symm
  | draw q k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b u)).trans (mean_bind ..).symm)
  | ask x k ih =>
    have e : G.watch a x u = (if a x then pure False else G.hit u.1 x).bind fun e =>
        (G.host false x u.1).bind fun r => .ret (r.1, r.2, u.2 ∨ e) := by
      unfold Games.watch; split <;> rfl
    simp only [Prog.serve, e, mean_fixed_bind, mean_fixed_ret, ih, mean_const]
theorem serve_carry {W : Type} (host : (x : Q) → σ → Prog Z V (R x × σ)) (w : W) (p : Prog Q R α) (s : σ) :
    p.serve (fun x (u : W × σ) => (fun r => (r.1, u.1, r.2)) <$> host x u.2) (w, s) =
      (fun r => (r.1, w, r.2)) <$> p.serve host s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    rw [Prog.serve, Law.map_bind]
    exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (Law.bind_assoc ..).symm
theorem unread : Unread := by
  intro Q Z W σ R V E ω start host host' hit a o ε hε hE share P
  refine Env.pr_le_ofReal _ hε ((mean_ind_true _).symm.trans_le (tabled_le hE _ _ fun g => ?_))
  let G : Games R V := ⟨W × σ, do pure (← sample ω, ← start),
    fun b x u => if b then host' x u else (fun r => (r.1, u.1, r.2)) <$> host x u.2, hit⟩
  let φ (r : Q × W × σ) := ind (a r.1 ∧ o r.1) * fixed g (hit r.2 r.1) True
  have step (w s) : mean (fixed g ((P.serve (G.watch a) ((w, s), False)).bind fun r => (hit r.2.1 r.1).bind fun e =>
      .ret (a r.1 ∧ o r.1 ∧ ¬ r.2.2 ∧ e))) ind ≤ mean (fixed g (P.serve host s)) fun r => φ (r.1, w, r.2) := by
    rw [mean_fixed_bind]
    refine (mean_mono _ fun r _ => ?_).trans ((mean_watch G a g P ((w, s), False) φ).trans_le (le_of_eq ?_))
    · simp only [φ, mean_fixed_bind, mean_fixed_ret, ← mean_ind_true, ← mean_mul, ← ind_and]
      exact mean_mono _ fun e _ => ind_mono fun u => ⟨⟨u.1, u.2.1⟩, u.2.2.2⟩
    · refine (congrArg (fun p => mean (fixed g p) φ) (serve_carry host w P s)).trans ?_
      simp only [Law.map_eq, mean_fixed_bind, mean_fixed_ret]
  refine le_trans (b := mean ω fun w => mean (fixed g start) fun s =>
    mean (fixed g (P.serve host s)) fun r => φ (r.1, w, r.2)) ?_ ?_
  · refine (mean_bind ..).trans_le (mean_mono _ fun w _ => ?_)
    refine (congrArg (fun p => mean (fixed g p) ind) (Law.bind_assoc start _ _)).trans_le ?_
    exact (mean_fixed_bind ..).trans_le (mean_mono _ fun s _ => step w s)
  · rw [mean_comm]
    refine mean_le _ fun s _ => ?_
    rw [mean_comm]
    refine mean_le _ fun r _ => ?_
    simp only [φ, mean_mul]
    by_cases u : a r.1 ∧ o r.1
    · rw [ind_pos u, one_mul]; exact share g r.2 r.1 u.1 u.2
    · rw [ind_neg u, zero_mul]; exact zero_le
end Vrf.Qrom
