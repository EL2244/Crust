import Vrf.Qrom.Witness.Roots
import Vrf.Qrom.Witness.Counted
import Vrf.Qrom.Played
/-! # Further controls for the planting and hiding lemmas, quantum witnesses, and witnesses for Played -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common Function
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono mean_add
open scoped ENNReal

/-! ## Controls -/
abbrev Count := Two (fun _ : Unit => Unit) fun _ : Unit => ℕ
/-- An environment that counts the calls inl and tells the count at inr. -/
def counter : Env (Unit ⊕ Unit) Count := LiftWitness.counting
/-- The first game makes a call below and drops its answer. -/
def idle : Games (fun _ : Unit => Unit) Count :=
  ⟨Unit, pure (), fun b _ s => if b then .ask (.inl ()) fun _ => .ret ((), s) else .ret ((), s), fun _ _ => pure False⟩
/-- Hide needs Tabled: all else holds at ε = 0, and the gain is 1. -/
def NeedsTabled : Prop := let out (_ _ : Unit) : Prog _ Count Prop := .ask (.inr ()) fun n => .ret (n = 1)
  idle.Ok all all ∧ idle.Hidden counter all all 0 ∧ Counted all all 0 0 0 1 (call () : Prog Unit (fun _ => Unit) _) ∧
  idle.event counter all (call ()) = 0 ∧ idle.chance counter true (call ()) out = 1 ∧ idle.chance counter false (call ()) out = 0
/-- Unread and Given need Tabled: no fixed table is hit, and the counter always is. -/
def UnreadNeedsTabled : Prop := 
  let hit : Prog _ Count Prop := .ask (.inr ()) fun n => .ask (.inl ()) fun _ => .ask (.inr ()) fun n' => .ret (n ≠ n')
  (∀ g, fixed g hit True = 0) ∧ counter.Pr hit = 1
/-- As told, where the message that tells the secret is the event. -/
def warned : Games (fun _ : Option (Fin 8) => Fin 8) Nothing := { told with hit := fun s x => pure (x = some s ∨ x = none) }
/-- Hidden ends at the event: points that the event shows are hidden at 1/8, where told hides nothing. The host that
always answers 0 meets the premise of Until. -/
def UntilEvent : Prop := warned.Ok (·.isSome) (·.isSome) ∧ warned.Hidden .closed (·.isSome) (·.isSome) (1 / 8) ∧
  (∀ g x (s : Fin 8), x.isSome ∨ fixed g (warned.hit s x) = .pure False → fixed g (warned.host false x s) = .pure (0, s)) ∧
  ∀ ε, told.Hidden .closed (·.isSome) (·.isSome) ε → 1 ≤ ε
/-- Family needs still hosts. These note the call of their point. A layer with no slot reads both points, so the score
is 1, where the loads and ε' are 1/2 and q = h = 0. -/
def NeedsStill : Prop := let H (i x : Bool) (s : Option Bool) : PMF (Unit × Option Bool) := .pure ((), if x = i then some i else s)
  let p : Prog Bool (fun _ => Unit) Unit := .ask false fun _ => .ask true .ret
  Counted all all 2 0 1 0 p ∧ (∀ x s, ∑' i, unif Bool i * ind (H i x s ≠ .pure ((), s)) ≤ 2⁻¹) ∧
  (∀ s, ∑' i, unif Bool i * ind (s = some i) ≤ 2⁻¹) ∧
  ∑' i, unif Bool i * mean (lawWith (H i) p none) (fun y => ind (y.2 = some i)) = 1
/-- The larger load is taken table by table. Two plantings on different points have the mean load 1/2 each, and their
join has the mean load 1. -/
def JoinsByTable : Prop := let tab (w : Bool × Bool × Bool) (z : Bool) := if z then w.2.1 else w.2.2
  ∃ P P' : Planting (Bool × Bool × Bool) Unit, (∀ w z, P.load tab w z = 0 ∨ P'.load tab w z = 0) ∧
  mean (unif _) (fun w => ⨆ z, P.load tab w z) = 2⁻¹ ∧ mean (unif _) (fun w => ⨆ z, P'.load tab w z) = 2⁻¹ ∧
  mean (unif _) (fun w => ⨆ z, (P.join P').load tab w z) = 1
/-- Budget asks no more than Caps. -/
def BudgetPin : Prop := ∀ (Q α : Type) (R : Q → Type) (S : Regs) (t : Tree S Q R α) a o j q d h,
  t.Caps o (Reads a o · j) q d h → Budget a o j t q d h

/-! ## One quantum query against close samples and cells -/
/-- A bit that is 1 with chance 1/8. -/
def tilted (_ : Fin 2) : PMF (ZMod 2) := (unif (Fin 8)).map fun v => if v = 0 then 1 else 0
/-- Deutsch's query on two such bits gains 7/32, above the bound 1/8 for a classical call. -/
def CloseQuantum : Prop := let p : Prog (Fin 2) (fun _ => ZMod 2) Prop := (· = 1) <$> Wit.deutsch.shadow ()
  (∀ z v, .ofReal (1 - 1 / 8) * PMF.pure 0 v ≤ tilted z v) ∧ Counted all all 1 1 1 0 p ∧
  (Env.random tilted).Pr p = 7 / 32 ∧ (Env.random fun _ => .pure 0).Pr p = 0
/-- The same query on two cells of Shown. -/
def CellsQuantum : Prop := let a (x : Bool × Fin 2) := !x.1
  let p : Prog (Bool × Fin 2) (fun _ => Fin 8) (ZMod 2) :=
    (Wit.deutsch.shadow ()).via fun x => .ask (false, x) fun r => .ret (if r = 1 then 1 else 0)
  Counted a a 1 1 1 0 p ∧ (shows (Fin 2)).chance (.random fun _ => unif _) true p (fun r _ => pure (r = 1)) = 7 / 32 ∧
  (shows (Fin 2)).chance (.random fun _ => unif _) false p (fun r _ => pure (r = 1)) = 0

/-! ## Played -/
/-- Deutsch's algorithm on a table whose point 0 is a private oracle is played at one query. A layer and a counted
call are not free. -/
def PlayedMet : Prop := let V (_ : Unit) := ZMod 2
  let p : Prog (Fin 2 ⊕ Unit) (Two (fun _ => ZMod 2) V) (ZMod 2) :=
    (Wit.deutsch.shadow ()).via fun x => if x = 0 then .ask (.inr ()) .ret else .ask (.inl x) .ret
  Played (Sum.elim all all) (Sum.elim all fun _ => false) 1 1 1 0 (fun _ : Unit => p) ∧
  Played all all 1 1 1 0 (fun _ : Unit => aside (fun _ => unif (ZMod 2)) p) ∧
  (∀ n m, ¬ Played all all n m 0 1 fun _ : Unit => probe) ∧
  ∀ n m, ¬ Played all all n m 0 0 fun _ : Unit => (call () : Prog Unit (fun _ => Bool) Bool)
def NeedsClaim : Prop := NeedsTabled ∧ UnreadNeedsTabled ∧ UntilEvent ∧ NeedsStill ∧ JoinsByTable ∧ BudgetPin ∧
  CloseQuantum ∧ CellsQuantum ∧ PlayedMet

theorem needsTabled : NeedsTabled := by
  refine ⟨⟨?_, fun _ _ => trivial, fun _ _ _ _ => rfl⟩, fun P => ?_, .classical ⟨le_rfl, fun _ => trivial⟩, event_all _ _ _, ?_, ?_⟩
  · rintro (_ | _) x s _
    · exact ⟨.ret (), trivial, rfl⟩
    · exact ⟨.ask (.inl ()) fun _ => .ret (), fun _ => trivial, rfl⟩
  · refine (Prog.Below.pr (p' := P.serve (idle.watch all) ((), False) >>= fun _ => pure False)
      (.right _ fun _ => .pure fun u => u.2.2.2) _).trans (le_of_eq ?_)
    simp [Env.pr_eq_mean, mean_lawWith_map]
  all_goals simp [Games.chance, Env.Pr, Env.law, idle, counter, LiftWitness.counting, call, bind, Prog.bind, Prog.serve, lawWith, pure, PMF.pure_map]
theorem unreadNeedsTabled : UnreadNeedsTabled :=
  ⟨fun g => by simp [fixed], by simp [Env.Pr, Env.law, counter, LiftWitness.counting, lawWith, PMF.pure_map]⟩
theorem untilEvent : UntilEvent := by
  refine ⟨⟨needsHidden.1.1, fun _ _ => trivial, fun g x s u => needsHidden.1.2.2 g x s (u.imp_right fun v =>
    congrArg PMF.pure (eq_false fun e => pure_false v (.inl e)))⟩, fun P => ?_, ?_, fun ε h => ?_⟩
  · let F (P : Prog (Option (Fin 8)) (fun _ => Fin 8) (Option (Fin 8))) (e : Prop) (s : Fin 8) := mean (fixed (fun _ => ())
      ((P.serve (warned.watch (·.isSome)) (s, e)).bind fun r => (warned.hit r.2.1 r.1).bind fun c =>
        .ret (r.1.isSome ∧ r.1.isSome ∧ ¬ r.2.2 ∧ c))) ind
    have key (e : Prop) : mean (unif _) (F P e) ≤ ind (¬ e) * .ofReal (1 / 8) := by
      induction P generalizing e with
      | ret x =>
        rw [← show _ = ENNReal.ofReal (1 / 8) from eighth' (x.getD 0), ← mean_mul]
        refine mean_mono _ fun s _ => (mean_pure _ ind).trans_le ?_
        rw [← ind_and]
        refine ind_mono fun u => ⟨u.2.2.1, ?_⟩
        rcases x with _ | x
        · simp at u
        · exact Option.some.inj (u.2.2.2.resolve_right nofun)
      | draw l k ih =>
        refine le_trans (le_of_eq ((congrArg _ (funext fun s => mean_bind ..)).trans (mean_comm ..))) ?_
        exact (mean_mono _ fun b _ => ih b e).trans_eq (mean_const ..)
      | ask x k ih =>
        rcases x with _ | x
        · refine le_trans (le_of_eq ?_) zero_le
          refine (congrArg _ (funext fun s => ?_)).trans (mean_const _ 0)
          have := ih s (e ∨ (none = some s ∨ (none : Option (Fin 8)) = none))
          rw [ind_neg (by simp), zero_mul, nonpos_iff_eq_zero, mean, ENNReal.tsum_eq_zero] at this
          exact (mul_eq_zero.1 (this s)).resolve_left (by simp)
        · exact le_trans (le_of_eq (congrArg _ (funext fun s => by
            simp only [F, warned, told, Games.watch, Prog.serve]; simp [bind, Prog.bind, pure]))) ((ih 0 (e ∨ False)).trans_eq (by simp))
    rw [Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (((mean_bind ..).trans_le (key False)).trans_eq (by simp))
  · rintro g (_ | x) s u
    · exact (pure_false (u.resolve_left nofun) (.inr rfl)).elim
    · rfl
  · refine (pr_closed _ _ zero_le_one (fun s => ?_) (mean_const _ _)).ge.trans (h (.ask none fun s => .ret (some s)))
    exact (mean_pure _ ind).trans (by simp)
theorem needsStill : NeedsStill := by
  unfold NeedsStill
  intro H p
  have half (y : Bool) {E : Bool → Prop} (u : ∀ i, E i → i = y) : ∑' i, unif Bool i * ind (E i) ≤ 2⁻¹ :=
    (mean_ind_mono (unif Bool) fun i _ => u i).trans_eq (by rw [mean_ind_eq, unif_apply]; simp)
  refine ⟨?_, fun x s => half x fun i u => by_contra fun e => u (by simp [H, Ne.symm e]),
    fun s => half (s.getD true) fun i u => by simp [u], ?_⟩
  · refine counted_tree (t := .layer (S := bare) ∅ (fun _ => p) (.ret ())) mass_bare
      ⟨fun _ => ⟨rfl, one_le_two, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩, le_rfl, le_rfl, trivial⟩ (.of_eq rfl)
  · refine .trans (congrArg (mean (unif Bool)) (funext fun i => ?_)) (mean_const _ 1)
    cases i <;> simp [H, p, lawWith]
theorem joinsByTable : JoinsByTable := by
  unfold JoinsByTable
  intro tab
  refine ⟨⟨Unit, fun w _ => ind (w.1 = true), fun w _ => (w.1, !w.2.1, w.2.2), fun _ _ _ => True⟩,
    ⟨Unit, fun w _ => ind (w.1 = false), fun w _ => (w.1, w.2.1, !w.2.2), fun _ _ _ => True⟩, ?_, ?_, ?_, ?_⟩
  · rintro w (_ | _) <;> simp [Planting.load, tab]
  all_goals
    simp [Common.mean_unif, Planting.load, Planting.join, tab, iSup_bool_eq, tsum_fintype, Fintype.sum_prod_type]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
theorem budgetPin : BudgetPin := by
  intro Q α R S t a o j q d h u
  induction t generalizing q d h with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b _ _ _ (u b hb)
  | ask x k ih => exact ⟨u.1, fun r => ih r _ _ _ (u.2 r)⟩
  | act m op k ih => exact ⟨u.1, fun i => ih i _ _ _ (u.2 i)⟩
  | layer l f k ih => exact .inr ⟨u.1, u.2.1, u.2.2.1, ih _ _ _ u.2.2.2⟩
/-- Programs with one law on each table have one law on random oracles. -/
theorem two_cells {V : Type} (ν : PMF V) (p : Prog (Fin 2) (fun _ => V) Prop) (E : V → V → Prop)
    (e : ∀ g, fixed g p = .pure (E (g 0) (g 1))) :
    (Env.random fun _ => ν).Pr p = (mean ν fun u => mean ν fun v => ind (E u v)).toReal := by
  have : (Env.random fun _ => ν).law p = (Env.random fun _ : Fin 2 => ν).law (.ask 0 fun u => .ask 1 fun v => .ret (E u v)) := by
    rw [law_random_pi, law_random_pi]; simp only [e, fixed]
  rw [Env.Pr, this, Env.law_random, ← mean_ind_true, Close.lazy_none rfl, mean_bind]
  refine congrArg _ (congrArg _ (funext fun u => ?_))
  rw [Close.lazy_none (by simp), mean_bind]
  exact congrArg _ (funext fun v => mean_pure _ ind)
theorem tilt (f : ZMod 2 → ℝ≥0∞) : mean (unif (Fin 8)) (fun v => f (if v = 0 then 1 else 0)) = (f 1 + 7 * f 0) / 8 := by
  rw [Common.mean_unif, Fin.sum_univ_succ]; simp
theorem seven : (mean (unif (Fin 8)) fun u => mean (unif (Fin 8)) fun v =>
    ind ((if u = 0 then 1 else 0) + (if v = 0 then 1 else 0) = (1 : ZMod 2))).toReal = 7 / 32 := by
  have e : (1 : ZMod 2) + 1 ≠ 1 := by decide
  rw [tilt fun a => mean (unif (Fin 8)) fun v => ind (a + (if v = 0 then 1 else 0) = 1), tilt fun b => ind (1 + b = 1),
    tilt fun b => ind (0 + b = 1), ind_neg e]
  simp [ENNReal.toReal_add, ENNReal.div_eq_top, ENNReal.mul_eq_top]; norm_num
theorem closeQuantum : CloseQuantum := by
  have run (g) : fixed g ((· = 1) <$> Wit.deutsch.shadow ()) = .pure (g 0 + g 1 = 1) :=
    (fixed_bind' g _ _).trans (by rw [LiftWitness.deutsch_fixed, PMF.pure_bind]; rfl)
  refine ⟨fun z v => ?_, oneQuery.1.map _, (two_cells (tilted 0) _ (· + · = 1) run).trans ?_,
    (two_cells _ _ (· + · = 1) run).trans (by simp)⟩
  · by_cases h : v = 0
    · subst h
      rw [tilted, ← mean_ind_eq (unif _ |>.map _), mean_map, tilt fun b => ind (b = 0), show (1 - 1 / 8 : ℝ) = 7 / 8 by norm_num,
        ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    · simp [h]
  · simp only [tilted, mean_map]; exact seven
theorem cellsQuantum : CellsQuantum := by
  unfold CellsQuantum
  intro a p
  have serve (b : Bool) (g : Fin 2 → Fin 8) (t : Prog (Fin 2) (fun _ => ZMod 2) (ZMod 2)) :
      fixed g (((t.via fun x => .ask (false, x) fun r : Fin 8 => .ret (if r = 1 then 1 else 0)).serve ((shows (Fin 2)).host b)
        ([] : List (Fin 2))).bind fun r => .ret (r.1 = 1)) = (fixed (fun x => if b ∧ g x = 0 then 1 else 0) t).map (· = 1) := by
    induction t with
    | ret y => exact (PMF.pure_map (· = 1) y).symm
    | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
    | ask x k ih =>
      rw [fixed, ← ih]
      cases b
      · rfl
      · by_cases h : g x = 0 <;> simp [Prog.via, Prog.bind, Prog.serve, shows, fixed, h]
  have run (b : Bool) := two_cells (unif (Fin 8)) _ (fun u v => (if b ∧ u = 0 then 1 else 0) + (if b ∧ v = 0 then 1 else 0) = (1 : ZMod 2))
    fun g => (serve b g _).trans (by rw [LiftWitness.deutsch_fixed, PMF.pure_map])
  exact ⟨oneQuery.1.via (k := 1) fun x => ⟨rfl, le_rfl, fun _ => trivial⟩, (run true).trans (by simpa using seven),
    (run false).trans (by simp)⟩
theorem playedMet : PlayedMet := by
  unfold PlayedMet
  intro V p
  have one : Played (Sum.elim all all) (Sum.elim all fun _ => false) 1 1 1 0 (fun _ : Unit => p) :=
    (plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ (oneQuery.1.via (k := 1) fun x => by
      split <;> exact ⟨rfl, by simp, fun _ => trivial⟩)
  exact ⟨one, (asides _ _ _ _ _ _ _ _ _ _ _ _ _ (.inl inferInstance)).1 _ one,
    fun n m u => (floors.2.2.2 n m).2.2 (((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ u).1 ()),
    fun n m u => callsCount.1 n m (((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ u).1 ())⟩
theorem needsClaim : NeedsClaim :=
  ⟨needsTabled, unreadNeedsTabled, untilEvent, needsStill, joinsByTable, budgetPin, closeQuantum, cellsQuantum, playedMet⟩
end Vrf.Qrom.Witness
