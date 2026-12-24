import Vrf.Qrom.Proof.Hide.Close
import Quantum.Witness.HideCase
import Quantum.Lift.Witness.Lift
/-! # Witnesses and controls for the hiding lemma -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common Function
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono
open scoped ENNReal

/-- Games exist as soon as each call has an answer. -/
instance {Q Z : Type} {R : Q → Type} {V : Z → Type} [∀ x, Nonempty (R x)] : Nonempty (Games R V) :=
  ⟨⟨Unit, pure (), fun _ _ s => pure (Classical.arbitrary _, s), fun _ _ => pure False⟩⟩

/-! ## One marked point among eight -/
abbrev Nothing : Empty → Type := fun _ => Unit
/-- A secret point is drawn. The first game marks it, and the second marks no point. This is the form of Unread. -/
def spots (N : ℕ) [NeZero N] : Games (fun _ : Fin N => Bool) Nothing := ⟨Fin N × Unit, do pure (← sample (unif (Fin N)), ← pure ()),
  fun b x u => if b then pure (decide (x = u.1), u) else (fun r => (r.1, u.1, r.2)) <$> pure (false, u.2), fun u x => pure (x = u.1)⟩
abbrev spot := spots 8
def yes {σ Z : Type} {V : Z → Type} (r : Bool) (_ : σ) : Prog Z V Prop := pure (r = true)
def probe : Prog (Fin 8) (fun _ => Bool) Bool := (Hiding.Wit.probe (M := 8) Hiding.Wit.single (· = 1)).shadow ()
/-- The premises of Hide hold together at ε = 1/8, and at no smaller ε. -/
def Spotted : Prop := Tabled Env.closed all ∧ spot.Ok all all ∧ spot.Hidden .closed all all (1 / 8) ∧
  ∀ ε, spot.Hidden .closed all all ε → 1 / 8 ≤ ε
/-- One classical call gains h ε exactly. One quantum query gains 7/16, more than a classical call, under the bound
2 sqrt(1/8) < 1. -/
def Gains : Prop := (∀ p : Prog (Fin 8) _ Bool, spot.event .closed all p = 0) ∧
  (Counted all all 0 0 0 1 (call 0 : Prog (Fin 8) (fun _ => Bool) _) ∧ spot.chance .closed true (call 0) yes = 1 / 8 ∧
    spot.chance .closed false (call 0) yes = 0) ∧
  Counted all all 1 1 1 0 probe ∧ spot.chance .closed true probe yes = 7 / 16 ∧ spot.chance .closed false probe yes = 0 ∧
  2 * √(1 / 8 : ℝ) < 1
/-- The event is needed. If each call is a message, all counts and ε are 0, and the event is the whole gain. -/
def NeedsEvent : Prop := let no (_ : Fin 8) := false
  spot.Ok no no ∧ spot.Hidden .closed no no 0 ∧ Counted no no 0 0 0 0 (call 0 : Prog (Fin 8) (fun _ => Bool) _) ∧
  spot.event .closed no (call 0) = 1 / 8
/-- The last clause of Ok is needed: with oracle calls that do not count, all else holds at ε = 0 and counts 0. -/
def NeedsAgree : Prop := let no (_ : Fin 8) := false
  ¬ spot.Ok all no ∧ spot.Hidden .closed all no 0 ∧ Counted all no 0 0 0 0 (call 0 : Prog (Fin 8) (fun _ => Bool) _)
/-- The same secret, which both games tell at the message none. -/
def told : Games (fun _ : Option (Fin 8) => Fin 8) Nothing := ⟨Fin 8, sample (unif _), fun
  | _, none, s => pure (s, s)
  | b, some x, s => pure (if b ∧ x = s then 1 else 0, s), fun s x => pure (x = some s)⟩
/-- Hidden is needed, and the share of a point is not enough if the second game reads the secret. Each point is hit by
1/8 of the secrets, there is no event, and one call gains 1. -/
def NeedsHidden : Prop := let p : Prog (Option (Fin 8)) (fun _ => Fin 8) Bool := .ask none fun s => .ask (some s) fun r => .ret (r = 1)
  told.Ok (·.isSome) (·.isSome) ∧ (∀ x, mean (unif (Fin 8)) (fun s => ind (x = some s)) ≤ .ofReal (1 / 8)) ∧
  Counted (·.isSome) (·.isSome) 0 0 0 1 p ∧ told.event .closed (·.isSome) p = 0 ∧
  told.chance .closed true p yes = 1 ∧ told.chance .closed false p yes = 0
/-- Tabled excludes something: an environment that counts oracle calls is no mixture. -/
def NotTabled : Prop := ¬ Tabled LiftWitness.counting Sum.isLeft

/-! ## Cells that are shown one by one, and close samples -/
/-- Each point x has a cell. The message (true, x) shows it. At the oracle call (false, x) the first game says 1 if the
cell is not shown and holds 0. -/
def shows (X : Type) : Games (fun _ : Bool × X => Fin 8) fun _ : X => Fin 8 := ⟨List X, pure [], fun
  | _, (true, x), s => .ask x fun v => .ret (v, x :: s)
  | b, (false, x), s => if b ∧ x ∉ s then .ask x fun v => .ret (if v = 0 then 1 else 0, s) else .ret (0, s),
  fun s x => if ¬ x.1 ∧ x.2 ∉ s then .ask x.2 fun v => .ret (v = 0) else .ret False⟩
/-- The premises of Cells and Ok hold at 1/8 on any set of points, and one call gains 1/8. -/
def Shown : Prop := ∀ X : Type, let G := shows X; let a (x : Bool × X) := !x.1; let ν (_ : X) := unif (Fin 8)
  G.Ok a a ∧ Leaves (fun r => ∀ x : Bool × X, x.2 ∈ r.2 → x.2 ∈ (r.1 : List X)) (logged G.start) ∧
  (∀ y (s : List X), Leaves (fun r => ∀ x : Bool × X, x.2 ∈ r.2 ∨ x.2 ∈ s → x.2 ∈ (r.1.2 : List X)) (logged (G.host false y s))) ∧
  (∀ g (s : List X) x, x.2 ∈ s → fixed g (G.hit s x) = .pure False) ∧
  (∀ g s x, mean (ν x.2) (fun v => fixed (update g x.2 v) (G.hit s x) True) ≤ .ofReal (1 / 8)) ∧
  ∀ x, G.chance (.random ν) true (call (false, x)) (fun r _ => pure (r = 1)) = 1 / 8 ∧
    G.chance (.random ν) false (call (false, x)) (fun r _ => pure (r = 1)) = 0
/-- A bit that is true with chance 1/8 holds the share 7/8 of the sure bit false. One call gains h ε exactly. If the
call does not count, the counts are 0, so laws must agree at such points. -/
def CloseBits : Prop := let ν (_ : Unit) := (unif (Fin 8)).map fun v => decide (v = 0); let ν' (_ : Unit) := PMF.pure false
  let p : Prog Unit (fun _ => Bool) Prop := .ask () fun r => .ret (r = true)
  (∀ z v, .ofReal (1 - 1 / 8) * ν' z v ≤ ν z v) ∧ (∀ z, statDist (ν z) (ν' z) ≤ 1 / 8) ∧ Counted all all 0 0 0 1 p ∧
  Counted all (fun _ => false) 0 0 0 0 p ∧ (Env.random ν).Pr p = 1 / 8 ∧ (Env.random ν').Pr p = 0
def HideClaim : Prop := Spotted ∧ Gains ∧ NeedsEvent ∧ NeedsAgree ∧ NeedsHidden ∧ NotTabled ∧ Shown ∧ CloseBits

theorem eighth (w : Fin 8) : mean (unif (Fin 8)) (fun v => ind (v = w)) = .ofReal (1 / 8) := by
  rw [mean_ind_eq, unif_apply, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
theorem eighth' (w : Fin 8) : mean (unif (Fin 8)) (fun v => ind (w = v)) = .ofReal (1 / 8) := by simpa only [eq_comm] using eighth w
/-- A chance with no oracle below, after a first draw. -/
theorem pr_closed {β : Type} (l : PMF β) (k : β → Prog Empty Nothing Prop) {F : β → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ b, mean (fixed (fun _ => ()) (k b)) ind = F b) (m : mean l F = .ofReal c) : Env.closed.Pr (.draw l k) = c := by
  rw [Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
  exact (congrArg _ ((mean_bind ..).trans ((congrArg _ (funext e)).trans m))).trans (ENNReal.toReal_ofReal hc)
theorem pure_false {P : Prop} (h : PMF.pure P = PMF.pure False) : ¬ P := fun p =>
  cast ((PMF.mem_support_pure_iff _ _).1 (h ▸ (PMF.mem_support_pure_iff P P).2 rfl)) p
theorem one_of {N : ℕ} [NeZero N] (w : Fin N) : mean (unif (Fin N)) (fun v => ind (w = v)) = .ofReal (1 / N) := by
  simp only [eq_comm (a := w)]
  rw [mean_ind_eq, unif_apply, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos N))]; simp
theorem spot_ok {N : ℕ} [NeZero N] {a o : Fin N → Bool} (h : ∀ x, a x → o x) : (spots N).Ok a o := by
  refine ⟨fun b x s _ => ?_, fun _ _ => trivial, fun g x s u => ?_⟩
  · cases b
    · exact ⟨.ret false, trivial, rfl⟩
    · exact ⟨.ret (decide (x = s.1)), trivial, rfl⟩
  · exact congrArg (fun b => PMF.pure (b, s)) (decide_eq_false (pure_false (u.resolve_left fun v => v.2 (h x v.1))))
theorem spot_hidden {N : ℕ} [NeZero N] (a o : Fin N → Bool) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, a x → o x → 1 / (N : ℝ) ≤ ε) :
    (spots N).Hidden .closed a o ε :=
  unread _ _ _ _ _ _ _ _ (pure ()) (fun _ s => pure (false, s)) _ _ a o ε hε (Lifting.tabled_fixed _ _) fun g s x ha ho => by
    refine le_trans (le_of_eq (.trans (congrArg _ (funext fun w => ?_)) (one_of x))) (ENNReal.ofReal_le_ofReal (h x ha ho))
    exact (mean_ind_true _).symm.trans (mean_pure _ ind)
theorem spotted : Spotted := by
  refine ⟨Lifting.tabled_fixed _ _, spot_ok fun _ u => u, spot_hidden _ _ (by norm_num) fun _ _ _ => by norm_num, fun ε h => ?_⟩
  refine (pr_closed _ _ (by norm_num) (fun w => ?_) (eighth' 0)).ge.trans (h (.ret 0))
  exact (mean_pure _ ind).trans (ind_congr (by simp))
theorem spot_chance {N : ℕ} [NeZero N] (b : Bool) (p : Prog (Fin N) (fun _ => Bool) Bool) {F : Fin N → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ w, fixed (fun x => b && decide (x = w)) p true = F w) (m : mean (unif _) F = .ofReal c) :
    (spots N).chance .closed b p yes = c := by
  refine pr_closed _ _ hc (fun w => .trans ?_ (e w)) m
  have run (p : Prog (Fin N) (fun _ => Bool) Bool) : mean (fixed (fun _ => ()) ((p.serve ((spots N).host b) (w, ())).bind
      fun r => yes r.1 r.2)) ind = mean (fixed (fun x => b && decide (x = w)) p) fun r => ind (r = true) := by
    induction p with
    | ret r => exact (mean_pure _ ind).trans (mean_pure r fun r => ind (r = true)).symm
    | draw q k ih => exact (mean_bind ..).trans ((congrArg _ (funext ih)).trans (mean_bind ..).symm)
    | ask x k ih => cases b <;> exact ih _
  exact (run p).trans (mean_ind_eq ..)
theorem gains : Gains := by
  have value (b : Bool) {c : ℝ} (hc : 0 ≤ c) (h : ∀ w, (fixed (fun x => b && decide (x = w)) probe true).toReal = c) :
      spot.chance .closed b probe yes = c :=
    spot_chance b _ hc (fun w => by rw [← h w, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]) (mean_const _ _)
  refine ⟨fun p => event_all _ _ p, ⟨.classical ⟨le_rfl, fun _ => trivial⟩, spot_chance _ _ (by norm_num) (fun w => ?_) (eighth' 0),
    spot_chance _ _ le_rfl (fun w => ?_) (mean_const _ _)⟩,
    ⟨Hiding.Wit.probe Hiding.Wit.single _, Hiding.Wit.probe_meets fun x => ⟨rfl, le_rfl, fun _ => trivial⟩, .refl _⟩, value _ (by norm_num) fun w => ?_,
    value _ le_rfl fun w => ?_, ?_⟩
  · simp [call, fixed, PMF.pure_apply, ind]
  · simp [call, fixed]
  · exact (Hiding.Wit.probe_value _ true w _ fun x => Hiding.Wit.law_single _ x).trans (by norm_num)
  · exact (Hiding.Wit.probe_value _ false w _ fun x => Hiding.Wit.law_single _ x).trans (by norm_num)
  · have : √(1 / 8 : ℝ) < 1 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
theorem needsEvent : NeedsEvent :=
  ⟨spot_ok fun _ u => u, spot_hidden _ _ le_rfl (fun _ => nofun), .classical (calls_none _),
    pr_closed _ _ (by norm_num) (fun w => (mean_pure (False ∨ 0 = w) ind).trans (ind_congr (iff_of_eq (false_or _)))) (eighth' 0)⟩
theorem needsAgree : NeedsAgree := by
  refine ⟨fun u => ?_, spot_hidden _ _ le_rfl (fun _ _ => nofun), .classical (calls_none _)⟩
  have : PMF.pure (decide ((0 : Fin 8) = 0), (0 : Fin 8), ()) = PMF.pure (false, 0, ()) :=
    u.2.2 (fun _ => ()) 0 (0, ()) (.inl ⟨rfl, nofun⟩)
  simpa using congrArg (· (false, 0, ())) this
theorem needsHidden : NeedsHidden := by
  refine ⟨⟨?_, fun _ _ => trivial, ?_⟩, ?_, .classical ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    pr_closed _ _ le_rfl (fun s => ?_) (mean_const _ _), pr_closed _ _ zero_le_one (fun s => ?_) (mean_const _ _),
    pr_closed _ _ le_rfl (fun s => ?_) (mean_const _ _)⟩
  · rintro b (_ | x) s h
    · cases h
    · exact ⟨.ret _, trivial, rfl⟩
  · rintro g (_ | x) s u
    · rfl
    · have : ¬ x = s := fun e => pure_false (u.resolve_left fun v => v.2 v.1) (congrArg some e)
      exact congrArg (fun b => PMF.pure (b, s)) ((if_neg fun v => this v.2).trans (if_neg fun v => this v.2).symm)
  · rintro (_ | x)
    · simp
    · simpa using (eighth' x).le
  all_goals exact (mean_pure _ ind).trans (by simp)
theorem shown : Shown := by
  intro X G a ν
  refine ⟨⟨?_, fun s x => ?_, ?_⟩, fun _ h => h, ?_, fun g s x h => ?_, fun g s x => ?_, fun x => ⟨?_, ?_⟩⟩
  · rintro b ⟨_ | _, x⟩ s h
    · simp only [G, shows]; split
      · exact ⟨.ask x fun v => .ret (if v = 0 then 1 else 0), fun _ => trivial, rfl⟩
      · exact ⟨.ret 0, trivial, rfl⟩
    · cases h
  · simp only [G, shows]; split
    · exact fun _ => trivial
    · trivial
  · rintro g ⟨_ | _, x⟩ s u
    · have u := u.resolve_left fun v => v.2 v.1
      by_cases h : x ∈ (show List X from s)
      · simp [G, shows, h]
      · simp only [G, shows, h, Bool.false_eq_true, not_false_eq_true, and_self, if_true, false_and, if_false, fixed] at u ⊢
        rw [if_neg (pure_false u)]
    · rfl
  · rintro ⟨_ | _, y⟩ s
    · simp [G, shows, logged, Leaves]
    · exact fun v x h => by simpa using h
  · simp [G, shows, h, fixed]
  · simp only [G, shows]; split
    · refine le_of_eq (.trans (congrArg _ (funext fun v => ?_)) (eighth 0))
      exact (mean_ind_true _).symm.trans ((mean_pure _ ind).trans (by rw [update_self]))
    · simp [fixed]
  · have e : G.host true (false, x) ([] : List X) = .ask x fun v => .ret (if v = 0 then 1 else 0, ([] : List X)) := by simp [G, shows]
    rw [Games.chance, Env.Pr, Env.law_random, ← mean_ind_true]
    refine (congrArg (fun p => (mean (lazy ν ((Prog.bind p _).bind _) _) ind).toReal) e).trans ?_
    refine (congrArg (fun p => (mean p ind).toReal) (Close.lazy_none rfl _)).trans ?_
    refine (congrArg _ ((mean_bind ..).trans ((congrArg _ (funext fun v => ?_)).trans (eighth 0)))).trans
      (ENNReal.toReal_ofReal (by norm_num))
    exact (mean_pure _ ind).trans (ind_congr (by split <;> simp [*]))
  · have e : G.host false (false, x) ([] : List X) = .ret (0, ([] : List X)) := by simp [G, shows]
    rw [Games.chance, Env.Pr, Env.law_random, ← mean_ind_true]
    refine (congrArg (fun p => (mean (lazy ν ((Prog.bind p _).bind _) _) ind).toReal) e).trans ?_
    exact (congrArg _ (mean_pure _ ind)).trans (by simp)
theorem closeBits : CloseBits := by
  unfold CloseBits
  intro ν ν' p
  have t : ν () true = .ofReal (1 / 8) := by
    rw [← mean_ind_eq, mean_map, ← eighth 0]; simp
  have f : ν () false = .ofReal (1 - 1 / 8) := by
    have := (ν ()).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, t] at this
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm ..).trans this)
  have run (μ : Unit → PMF Bool) : (Env.random μ).Pr p = (μ () true).toReal := by
    rw [Env.Pr, Env.law_random, ← mean_ind_true, Close.lazy_none rfl, mean_bind, ← mean_ind_eq]
    exact congrArg _ (congrArg _ (funext fun v => mean_pure _ ind))
  refine ⟨?_, fun _ => (statDist_le_iff (by norm_num)).2 ?_, .classical ⟨le_rfl, fun _ => trivial⟩, .classical (calls_none _),
    by rw [run, t, ENNReal.toReal_ofReal (by norm_num)], by simp [run, ν']⟩
  · rintro ⟨⟩ (_ | _)
    · simp [f, ν']
    · simp [ν']
  · rw [excess, tsum_fintype, Fintype.sum_bool, t, tsub_eq_zero_of_le (a := ν () false) (by simpa [ν'] using PMF.coe_le_one _ _), add_zero]
    exact tsub_le_self
theorem hideClaim : HideClaim :=
  ⟨spotted, gains, needsEvent, needsAgree, needsHidden, LiftWitness.logsFail, shown, closeBits⟩
end Vrf.Qrom.Witness
