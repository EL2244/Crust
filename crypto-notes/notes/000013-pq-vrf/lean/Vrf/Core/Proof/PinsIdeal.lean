import Vrf.Core.Proof.PinsBase
import Vrf.Core.Statement.PinsGroup
import Quantum.Lift.Proof.Layers
/-! # Pins on ideal games -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum MeasureTheory
open scoped ENNReal
variable {Q Z σ α : Type} {R : Q → Type} {V : Z → Type}

theorem law_aside (E : Env Q R) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) Prop) : E.law (aside ν p) True =
    Common.mean E.start fun s => Common.mean (lawWith (Common.under E.answer (keeps ν)) p (fun _ => none, s)) fun r => ind r.1 := by
  simp only [Env.law_true, aside, mean_lawWith_map, mean_lawWith_serve]
section
variable {S : System Q R} (M : S.Sim) (μ : S.Entry → PMF S.Out)
def nu : (z : M.Z ⊕ S.Entry) → PMF (Two M.V (fun _ : S.Entry => S.Out) z) := (M.game μ).ν
def mh : (x : Q ⊕ S.Ask) → M.τ × List (S.Act × Bool) → M.Below (Two R S.Reply x × M.τ × List (S.Act × Bool)) := (M.game μ).host
theorem mh_inl (x s) : mh M μ (.inl x) s = (fun r => (r.1, r.2, s.2)) <$> M.under s.2 (M.oracle x s.1) := rfl
theorem mh_output (e s) : mh M μ (.inr (.output e)) s = M.under s.2 (M.defined e s.1) >>= fun d => if d then
    (fun y => (some y, s)) <$> call (R := Two R (Two M.V fun _ => S.Out)) (.inr (.inr e)) else pure (none, s) := rfl
theorem mh_act (a s) : mh M μ (.inr (.act a)) s = M.under s.2 (M.agrees a s.1) >>= fun b =>
    M.under ((a, b.1) :: s.2) (M.act a b.1 b.2) >>= fun r => pure (r.1, r.2, (a, b.1) :: s.2) := rfl
theorem game_run (A) : (M.game μ).run A () =
    aside (nu M μ) (M.under [] M.start >>= fun y => Prod.fst <$> (A y.1).serve (mh M μ) (y.2, [])) :=
  congrArg (aside _) (bind_map_left _ _ _)
end
/-- A simulator leaves the table as it is at an entry that is not open. -/
theorem under_keeps {S : System Q R} (M : S.Sim) (μ : S.Entry → PMF S.Out) (h : (x : Q) → σ → PMF (R x × σ)) {l e}
    (he : ¬ S.Opened l e) (p : S.Reads M.V α) (u) (hu : u.1 (.inr e) = none) :
    ∀ r ∈ (lawWith (Common.under h (keeps (nu M μ))) (M.under l p) u).support, r.2.1 (.inr e) = none := by
  rw [System.Sim.under, lawWith_via]
  have side (z) (hz : z ≠ .inr e) (u) (hu : u.1 (.inr e) = none) :
      ∀ r ∈ (Common.under h (keeps (nu M μ)) (.inr z) u).support, r.2.1 (.inr e) = none := fun r hr => by
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simp only [keeps] at hw
    split at hw
    · rw [mem_lawWith_pure.1 hw]; exact hu
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hw; exact (@Function.update_of_ne _ _ (fun _ _ => propDecidable _) _ _ hz.symm _ _).trans hu
  refine lawWith_inv (Inv := fun u : Tab (Two M.V fun _ : S.Entry => S.Out) × σ => u.1 (.inr e) = none) (fun x u hu r hr => ?_) p hu
  rcases x with (x | z) | e'
  · rw [lawWith_call] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hw; exact hu
  · rw [lawWith_call] at hr; exact side (.inl z) (by simp) u hu r hr
  · dsimp only at hr
    split_ifs at hr with o
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_call] at hy
      exact side _ (fun e'' => he (Sum.inr.inj e'' ▸ o)) u hu y hy
    · rw [mem_lawWith_pure.1 hr]; exact hu
theorem leaves_via {Q' : Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    have (q : Prog Q' R' (R x)) : Leaves P (q.bind fun r => (k r).via h) := by
      induction q with
      | ret a => exact ih a (hp a)
      | draw l k ih => exact ih
      | ask x k ih => exact ih
    exact this _
theorem real_probe (d : Bool) : (leaky d).real .closed (probe d) = 1 := by
  simp [System.real, System.bare, Code.run, probe, req, ← bind_pure_comp, pr_bit, pr_pure]
section
variable {S : System Q R} (M : S.Sim) (μ : S.Entry → PMF S.Out) (h : (x : Q) → σ → PMF (R x × σ)) {e : S.Entry}
/-- The entry is closed and unread. -/
def Shut (e : S.Entry) (u : (M.τ × List (S.Act × Bool)) × Tab (Two M.V fun _ : S.Entry => S.Out) × σ) : Prop :=
  ¬ S.Opened u.1.2 e ∧ u.2.1 (.inr e) = none
abbrev step (x) (u : (M.τ × List (S.Act × Bool)) × Tab (Two M.V fun _ : S.Entry => S.Out) × σ) :=
  lawWith (Common.under h (keeps (nu M μ))) (mh M μ x u.1) u.2
variable {M μ h}
theorem shut_oracle {x u} (c : Shut M e u) : ∀ r ∈ (step M μ h (.inl x) u).support, Shut M e (r.1.2, r.2) := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨c.1, under_keeps M μ h c.1 _ _ c.2 y hy⟩
theorem shut_peek {x u} (c : Shut M e u) : ∀ r ∈ (step M μ h (.inr (.peek x)) u).support, Shut M e (r.1.2, r.2) := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨c.1, under_keeps M μ h c.1 _ _ c.2 y hy⟩
theorem shut_act {a u} (c : Shut M e u) : ∀ r ∈ (step M μ h (.inr (.act a)) u).support,
    ¬ S.Opened ((a, S.done a r.1.1) :: u.1.2) e → r.1.2.2 = (a, S.done a r.1.1) :: u.1.2 ∧ Shut M e (r.1.2, r.2) := fun x hx o => by
  obtain ⟨b, hb, hx⟩ := mem_lawWith_seq.1 hx
  obtain ⟨r, hr, hx⟩ := mem_lawWith_seq.1 hx
  obtain rfl := mem_lawWith_pure.1 hx
  have k := lawWith_leaves (leaves_via (lawWith_leaves (leaves_via (M.keeps a u.1.1) _) _ b hb) _) _ r hr
  rw [k] at o ⊢
  exact ⟨rfl, o, under_keeps M μ h o _ _ (under_keeps M μ h c.1 _ _ c.2 b hb) r hr⟩
theorem shut_output {u} (c : Shut M e u) (y : S.Out) :
    Common.mean (step M μ h (.inr (.output e)) u) (fun r => ind (r.1.1 = some y)) ≤ μ e y := by
  refine (mean_lawWith_seq ..).le.trans (mean_le _ fun d hd => ?_)
  have := under_keeps M μ h c.1 _ _ c.2 d hd
  cases d.1
  · simp
  · simp [mean_lawWith_map, lawWith_call, Common.under, keeps, this, mean_lawWith_sample, mean_ind_eq]; rfl
end
theorem half (b : Bool) : bit b ≤ 2⁻¹ := by simp
theorem read_le {S : System Q R} (M : S.Sim) (μ) (E : Env Q R) (A : S.Player Prop) {e} (h₀ : ¬ S.Opened [] e) (r : S.real E A = 1)
    (h : ∀ k u, u.1.2 = [] → Shut M e u → Common.mean (lawWith (Common.under E.answer (keeps (nu M μ))) ((A k).serve (mh M μ) u.1) u.2)
      (fun r => ind r.1.1) ≤ 2⁻¹) : 1 / 2 ≤ M.delta E μ A := by
  have : E.Pr ((M.game μ).run A ()) ≤ 1 / 2 := by
    refine Env.pr_le_ofReal _ (by norm_num) ?_
    rw [game_run, law_aside, show ENNReal.ofReal (1 / 2) = 2⁻¹ by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp]
    simp only [mean_lawWith_seq, mean_lawWith_map]
    exact mean_le _ fun s _ => mean_le _ fun y hy => h _ ((y.1.2, []), y.2) rfl ⟨h₀, under_keeps M μ _ h₀ _ _ rfl y hy⟩
  rw [System.Sim.delta, r]; exact le_trans (by linarith) (le_abs_self _)
theorem ideal : Ideal := by
  have real (l) (hl : l = [] ∨ l = [.act ()]) : (leaky true).real .closed (peeks true l) = 1 := by
    rcases hl with rfl | rfl <;> simp [System.real, System.bare, Code.run, peeks, asks, req, ← bind_pure_comp, pr_bit, pr_pure]
  have shut {d l} (h : ((), true) ∉ l) : ¬ (leaky d).Opened l () := fun ⟨_, a, b⟩ => h (a.subset b)
  refine ⟨real_probe _, ?_, ?_, ?_, fun M => read_le M _ _ _ (shut (by simp)) (real_probe _) fun k u hu c => ?_,
    fun M => read_le M _ _ _ (shut (by simp)) (real _ (.inl rfl)) fun k u hu c => ?_,
    fun M => read_le M _ _ _ (e := ()) (fun ⟨_, _, o⟩ => o) ?_ fun k u hu c => ?_⟩
  iterate 3
    rw [System.Sim.delta, game_run]
    try rw [real_probe]
    try rw [real _ (.inr rfl)]
    simp [aside, mh, nu, System.Sim.game, System.Sim.under, probe, peeks, asks, req, System.Opened, List.suffix_cons_iff, keeps,
      ← bind_pure_comp, pr_bit, pr_pure, System.real, System.bare, Code.run]
  · simp only [probe, req, serve_seq, serve_call, serve_pure, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_le _ fun r hr => mean_le _ fun r' hr' => ?_
    by_cases b : r.1.1.1 = false ∧ r'.1.1.1 = false
    · obtain ⟨e, c⟩ := shut_act c r hr (shut (by simp [hu, b.1]))
      obtain ⟨-, c⟩ := shut_act c r' hr' (shut (by simp [e, hu, b.1, b.2]))
      exact (mean_ind_mono _ fun _ _ w => w.2.2).trans ((shut_output c _).trans (half _))
    · exact mean_le _ fun _ _ => (ind_neg fun w => b ⟨w.1, w.2.1⟩).le.trans zero_le
  · simp only [peeks, asks, req, List.map_nil, makes_nil, pure_bind, serve_seq, serve_call, serve_pure, mean_lawWith_seq, mean_lawWith_pure]
    exact mean_le _ fun r hr => (shut_output (shut_peek c r hr) _).trans (half _)
  · simp only [System.real, Env.Pr, Env.law_random, ← mean_ind_true]
    simp [System.bare, Code.run, req, ← bind_pure_comp]
    simp [← Prog.ask_eq, Prog.pure_eq, lazy, mean_unif, ind]
  · simp only [req, left_call, serve_seq, serve_call, serve_pure, mean_lawWith_seq, mean_lawWith_pure]
    exact mean_le _ fun r hr => (shut_output (shut_oracle c r hr) _).trans (half _)

/-- Private oracles with one possible value at some points may be read at any of these points. -/
theorem aside_congr (E : Env Q R) (ν : (z : Z) → PMF (V z)) {p p' : Prog (Q ⊕ Z) (Two R V) α}
    (h : ∀ g, fixSide g p = fixSide g p') : E.law (aside ν p) = E.law (aside ν p') := by
  obtain ⟨Ω, _, μ, _, val, -, law⟩ := sideMean Z V ν
  refine congrArg E.start.bind (funext fun s => congrArg _ (Lifting.eq_of_means fun φ => ?_))
  refine (law Q α _ R p _ s φ).2.trans (.trans ?_ (law Q α _ R p' _ s φ).2.symm)
  simp only [h]
def fixer (g : (z : Z) → V z) : (x : Q ⊕ Z) → Prog Q R (Two R V x) | .inl x => call x | .inr z => pure (g z)
theorem fix_via (g : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) α) : fixSide g p = p.via (fixer g) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => cases x; exacts [congrArg _ (funext ih), ih _]
theorem fix_left (g : (z : Z) → V z) (p : Prog Q R α) : fixSide g (left p) = p := by rw [fix_via, left, via_via]; exact via_self p
theorem aside_left (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) : aside ν (left p) = p := by
  rw [aside, left, serve_via]
  exact (congrArg _ ((congrArg (p.serve · _) (by funext x s; exact serve_call (keeps ν) (.inl x) s)).trans (serve_still call p _))).trans
    (by simp [via_self])
theorem real_who (i : Fin 2) : ((badge true).system 2 false).real .closed (who true i) = if i = 0 then 1 / 2 else 0 := by
  fin_cases i <;> simp [System.real, System.bare, Code.run, who, req, each, ← bind_pure_comp, pr_bit, pr_pure]
theorem anonymous : Anonymous := by
  refine ⟨fun M => ?_, fun A => ?_⟩
  · have e : Env.closed.Pr ((M.game (.pure ())).run (who true 0) ()) = Env.closed.Pr ((M.game (.pure ())).run (who true 1) ()) := by
      refine congrArg (fun l : PMF Prop => (l True).toReal) (aside_congr _ _ fun g => ?_)
      refine (fixSide_bind ..).trans (.trans ?_ (fixSide_bind ..).symm)
      refine (congrArg (Prog.bind · _) (fixSide_bind ..)).trans (.trans ?_ (congrArg (Prog.bind · _) (fixSide_bind ..)).symm)
      refine (Law.bind_assoc ..).trans (.trans (congrArg _ (funext fun y => ?_)) (Law.bind_assoc ..).symm)
      have (i : Fin 2) : (M.game (.pure ())).host (.inr (.act (.prove i [y.1 0, y.1 1] () () ()))) y = _ :=
        if_pos (by fin_cases i <;> simp)
      change fixSide g (Prog.bind (Prog.bind ((M.game _).host _ y) _) _) = fixSide g (Prog.bind (Prog.bind ((M.game _).host _ y) _) _)
      rw [this, this]; rfl
    rw [Ring.Blind.delta, Ring.Blind.delta, real_who, real_who, e]
    have := abs_sub_le (1 / 2 : ℝ) (Env.closed.Pr ((M.game (.pure ())).run (who true 1) ())) 0
    rw [abs_sub_comm _ 0] at this
    simpa using this
  · rw [Ring.Blind.delta, abs_eq_zero, sub_eq_zero, System.real]
    refine congrArg (fun l : PMF Prop => (l True).toReal) ((congrArg _ (aside_left (faceless.game (.pure ())).ν _).symm).trans
      (aside_congr _ _ fun g => (fix_left g _).trans ?_))
    refine .trans ?_ (fix_via g _).symm
    refine .trans ?_ (via_bind ..).symm
    refine congrArg (Prog.draw bit) (funext fun a => congrArg (Prog.draw bit) (funext fun b => ?_))
    refine .trans ?_ (via_bind ..).symm
    erw [via_serve]
    have e : (fun i => ((Fin.cons (a, a) (Fin.cons (b, b) Fin.elim0) : Fin 2 → Bool × Bool) i).1) = Fin.cons a (Fin.cons b Fin.elim0) := by
      funext i; fin_cases i <;> rfl
    refine .trans ?_ (congrArg (Prog.bind · _) (serve_abs (fun s : (Fin 2 → Bool) × (Fin 2 → Bool) => (s.1, ()))
      (h := ((badge false).system 2 false).bare.host) ?_ _
        (_, fun i => ((Fin.cons (a, a) (Fin.cons (b, b) Fin.elim0) : Fin 2 → Bool × Bool) i).2)))
    · refine (congrArg (fun u => Prog.bind (Prog.serve _ (A u) (u, _)) _) e).trans (.symm ((Law.map_bind _ _ _).trans ?_))
      rfl
    · rintro (x | e | (⟨i, l, x, m, a⟩ | i) | p) s
      exacts [x.elim, rfl, by by_cases h : s.1 i ∈ l <;> simp [System.bare, Ring.Blind.game, h, fixer]; rfl, rfl, p.elim]
section
variable {S : Ring Q R} {n : ℕ} (M : S.Blind n) (μ : PMF S.Out)
def bnu : (z : M.Z ⊕ Fin n × S.In) → PMF (Two M.V (fun _ => S.Out) z) := (M.game μ).ν
def bh : (x : Q ⊕ (S.system n false).Ask) → (Fin n → S.PK) × M.τ → Prog _ (Two R (Two M.V fun _ : Fin n × S.In => S.Out))
    (Two R (S.system n false).Reply x × (Fin n → S.PK) × M.τ) := (M.game μ).host
theorem blind_run {t} (h : M.start = pure t) (A) : (M.game μ).run A () = aside (bnu M μ) (Prod.fst <$> (A t.1).serve (bh M μ) t) := by
  rw [Layer.run, Ring.Blind.game]; simp only [h]; rfl
end
theorem functions : Functions := by
  simp only [Functions, Ring.Blind.delta, blind_run echoes bit rfl]
  refine ⟨fun i j x y => ?_, ?_, ?_⟩
  · by_cases e : (i, x) = (j, y)
    · cases e; simp [aside, bh, bnu, Ring.Blind.game, req, keeps, ← bind_pure_comp, pr_bit, pr_pure]
    · simp [aside, bh, bnu, Ring.Blind.game, req, keeps, ← bind_pure_comp, pr_bit, pr_pure, e, Ne.symm e]
  all_goals simp [System.real, System.bare, Code.run, aside, bh, bnu, Ring.Blind.game, req, keeps, ← bind_pure_comp,
    pr_bit, pr_pure, each_pure]
end Vrf.Core.Pins
