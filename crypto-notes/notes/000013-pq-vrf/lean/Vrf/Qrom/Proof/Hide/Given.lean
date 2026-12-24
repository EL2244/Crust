import Vrf.Qrom.Proof.Hide.Top
import Vrf.Qrom.Proof.Hide.Close
/-! # Points that are hidden given the second game's view -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Function
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono mean_add mean_le
open scoped ENNReal
variable {W K : Type}

theorem by_view (ω : PMF W) (view : W → K) (F : K → W → ℝ≥0∞) :
    mean ω (fun w => F (view w) w) = ∑' k, mean ω fun w => ind (view w = k) * F k w := by
  unfold mean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  rw [tsum_eq_single (view w) fun k hk => by simp only [ind_neg hk.symm, zero_mul, mul_zero]]
  simp only [ind_true, one_mul]
theorem given : Given := by
  intro Q Z W K σ R V E ω view start host host' hit a o share ε hε hE avg small P
  refine Env.pr_le_ofReal _ hε ((mean_ind_true _).symm.trans_le (tabled_le hE _ _ fun g => ?_))
  let G : Games R V := ⟨W × σ, do let w ← sample ω; pure (w, ← start (view w)),
    fun b x u => if b then host' x u else (fun r => (r.1, u.1, r.2)) <$> host (view u.1) x u.2, hit⟩
  let φ (r : Q × W × σ) := ind (a r.1 ∧ o r.1) * fixed g (hit r.2 r.1) True
  have carry (w) (p : Prog Q R Q) (s) : p.serve (G.host false) (w, s) = (fun r => (r.1, w, r.2)) <$> p.serve (host (view w)) s := by
    induction p generalizing s with
    | ret b => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
    | ask x k ih =>
      refine (Law.map_bind _ (host (view w) x s) _).trans ?_
      exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (Law.bind_assoc ..).symm
  have step (w s) : mean (fixed g ((P.serve (G.watch a) ((w, s), False)).bind fun r => (hit r.2.1 r.1).bind fun e =>
      .ret (a r.1 ∧ o r.1 ∧ ¬ r.2.2 ∧ e))) ind ≤ mean (fixed g (P.serve (host (view w)) s)) fun r => φ (r.1, w, r.2) := by
    rw [mean_fixed_bind]
    refine (mean_mono _ fun r _ => ?_).trans ((mean_watch G a g P ((w, s), False) φ).trans_le (le_of_eq ?_))
    · simp only [φ, mean_fixed_bind, mean_fixed_ret, ← mean_ind_true, ← mean_mul, ← ind_and]
      exact mean_mono _ fun e _ => ind_mono fun u => ⟨⟨u.1, u.2.1⟩, u.2.2.2⟩
    · refine (congrArg (fun p => mean (fixed g p) φ) (carry w P s)).trans ?_
      simp only [Law.map_eq, mean_fixed_bind, mean_fixed_ret]
  refine le_trans (b := mean ω fun w => mean (fixed g (start (view w))) fun s =>
    mean (fixed g (P.serve (host (view w)) s)) fun r => φ (r.1, w, r.2)) ?_ (le_trans ?_ avg)
  · refine (mean_bind ..).trans_le (mean_mono _ fun w _ => ?_)
    refine (congrArg (fun p => mean (fixed g p) ind) (Law.bind_assoc (start (view w)) _ _)).trans_le ?_
    exact (mean_fixed_bind ..).trans_le (mean_mono _ fun s _ => step w s)
  · rw [by_view ω view fun k w => mean (fixed g (start k)) fun s => mean (fixed g (P.serve (host k) s)) fun r => φ (r.1, w, r.2),
      by_view ω view fun k _ => share k]
    refine ENNReal.tsum_le_tsum fun k => ?_
    simp only [← mean_mul]
    rw [mean_comm]
    refine mean_le _ fun s _ => ?_
    rw [mean_comm]
    refine mean_le _ fun r _ => ?_
    simp only [φ, mul_left_comm (ind (view _ = k)), mean_mul, mean_mul_const]
    by_cases u : a r.1 ∧ o r.1
    · rw [ind_pos u, one_mul, mul_comm]; exact small k g r.2 r.1 u.1 u.2
    · rw [ind_neg u, zero_mul]; exact zero_le

theorem hideTables : HideTables := by
  intro Z W K α V ω view tab tab' p win o j q d h ε hε c off small P P'
  let G : Games V fun _ : Empty => Unit := ⟨W × Unit, do let w ← sample ω; pure (w, ← (pure () : Prog _ _ Unit)),
    fun b x u => if b then .ret (tab u.1 x, u) else (fun r => (r.1, u.1, r.2)) <$> (.ret (tab' (view u.1) x, u.2) : Prog _ _ (V x × Unit)),
    fun u x => .ret (tab u.1 x ≠ tab' (view u.1) x)⟩
  have hE : Tabled Env.closed all := Lifting.tabled_fixed _ _
  have ok : G.Ok all o := by
    refine ⟨fun b x s _ => ?_, fun _ _ => trivial, fun g x s u => ?_⟩
    · cases b
      exacts [⟨.ret (tab' (view s.1) x), trivial, rfl⟩, ⟨.ret (tab s.1 x), trivial, rfl⟩]
    · have : tab s.1 x = tab' (view s.1) x := u.elim (fun u => off _ _ u.2) fun u => not_not.1 (of_eq_false (Hiding.Game.pure_inj u))
      exact congrArg (fun v => PMF.pure (v, s)) this
  have hid : G.Hidden Env.closed all o ε := given Z Empty W K Unit V _ _ ω view (fun _ => pure ())
    (fun k x s => .ret (tab' k x, s)) _ _ all o (fun _ => .ofReal ε) ε hε hE (mean_const _ _).le fun k g s x _ _ => by
      refine le_trans (mean_mono _ fun w _ => ?_) (small k x)
      rw [← mean_ind_true, mean_fixed_ret, ← ind_and]
      exact ind_mono fun u => ⟨u.1, u.1 ▸ u.2⟩
  have eq (b) : G.chance Env.closed b p (fun y u => .ret (win u.1 y)) = wins ω (fun w => cond b (tab w) (tab' (view w))) p win := by
    refine congrArg ENNReal.toReal ?_
    rw [← mean_ind_true, Env.closed, Lifting.law_fixed]
    refine (mean_bind ..).trans (congrArg _ (funext fun w => (mean_fixed_bind _ (p.serve (G.host b) (w, ())) _ _).trans ?_))
    generalize (fun _ : Empty => ()) = g
    change mean (fixed g (p.serve (G.host b) (w, ()))) (fun r => mean (PMF.pure (win r.2.1 r.1)) ind) = _
    simp only [mean_pure]
    clear c P P'
    induction p with
    | ret y => exact (mean_pure ..).trans (mean_pure y fun y => ind (win w y)).symm
    | draw q k ih => exact (mean_bind ..).trans ((congrArg _ (funext ih)).trans (mean_bind ..).symm)
    | ask x k ih => cases b <;> exact ih _
  have := hide _ _ _ _ _ G _ p (fun y u => .ret (win u.1 y)) all o j q d h ε hε hE ok hid c
  rwa [eq, eq, event_all, add_zero, add_zero] at this
end Vrf.Qrom
