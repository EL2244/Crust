import WalletProgram.LiveCut
import WalletProgram.SafetyFacts
import WalletProgram.LiveAtRequest
import WalletProgram.StreamingHost
import WalletProgram.FreshActClean
/-! LIVE on the streaming host, single accounts: one payment (pay_on), the whole alarm (live_on). -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (World Univ Chain Cfg Net Play PlayOn Mid Move liveCut LawN Le Near Leads)
variable {N : Net} {E : Env} {L : Link N E}
variable (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N) (dust : Nat) (Room : N.Key → Chain N → HushGames.Pay N.I → Bool → Prop) (calm : Nat → Prop)
/-- all that is assumed of node, engine, plans and device -/
structure LawsLive where
  (Λ : Laws L S U G) (Sg : LawS S U G) (O : LawO L S U G Λ.A) (Nm : LawN U G) (qu : LawQuo L S U G) (sa : ∀ p x, E.aid (E.same p x) = E.aid x)
  (Lk : LawLk S U G fun _ _ _ => False) (H : LawSy L S U) (X : LawEg L U) (Q : LawQk L U G) (B : Op.LawB S G X dust Room) (Y : PressSources.LawD L S U G X) (cm : Y.calm = calm) (Ga : PressSources.LawGa U)
  fl : ∀ {k k' p p'}, U.plan k (Prod.snd (Prod.snd p)) → U.plan k' (Prod.snd (Prod.snd p')) → PressSources.Fi U p → PressSources.Fi U p' → p.1 = p'.1 → E.txid p.2.2 = E.txid p'.2.2
  gp : 7 ≤ N.gap
/-- The cut for the acts tk: inputs come within gap of a pass (Near); a drop names an act; a pool payment of tk is said once, has the default life and is Plain if it opens a debt. All else is free. -/
def CutP (tk : Nat → Prop) (w : World L.prog) : Move L.prog → Prop
  | .act i (.inl x) sure _ => Near tk w i ∧ ∀ a lg v, x = .pay a false lg v → tk w.acts.length → lg = false ∧ ∀ h ∈ w.hosts[i]?, h.ln.edit = false → let u := HushGames.tell G { w with acts := w.acts ++ [x] } w.acts.length x
      (HushGames.debt G u (HushGames.slp u h) w.acts.length x !sure).isSome → Op.Plain G u h dust Room w.acts.length a false !sure
  | .act i (.inr j) .. => Near tk w i ∧ (tk j → ¬HushGames.Pool w j) | .new x => ∀ a lg v, x = .pay a false lg v → tk w.acts.length → lg = false
  | .drop i id _ => id < w.acts.length ∧ Near tk w i | .look i _ | .stale i _ | .tick i _ | .reply i .. | .forge i .. | .net i .. => Near tk w i | _ => True
/-- for the whole alarm: all acts, liveCut, debts end at calm lengths -/
def Cut (w : World L.prog) (m : Move L.prog) : Prop := liveCut w m = true ∧ CutP G dust Room (fun _ => True) w m ∧ ∀ v ∈ HushGames.step G w m, ∀ h ∈ v.hosts, ∀ a ∈ h.armed, HushGames.Pool v a.id → ∀ e ∈ a.owe, calm e
variable {S U G dust Room calm} (A : LawsLive S U G dust Room calm) (st : E.stream = true) (f : G.wf = true) (sg : G.grps = []) {w z : World L.prog} {tk : Nat → Prop}
def LawsLive.q : LawsQ L U G := ⟨S, A.Λ.A, A.Λ.K, A.Q, fun _ _ => True, by simp [sg], f⟩
include A in
theorem LawsLive.pc : 3 ≤ N.pace := by rw [A.Y.par.1]; decide
include sg in
theorem nf_of : NoFound G := by simp [NoFound, sg]
theorem cut_iv (p : PlayOn U G (Cut G dust Room calm) w) : HushGames.Iv w True fun _ x => x.short = true := p.iv fun _ _ c => ⟨fun _ => c.1, by rintro _ (rfl | ⟨_, _, _, rfl⟩) <;> exact c.1⟩
/-- request r was met by a later request t of the line, then again by u, while the game held it locked -/
def Twice (w : World L.prog) : Prop := ∃ u ∈ w.recs, ∃ r ∈ w.recs, Took True w w u r ∧ ∃ t ∈ w.recs, ∃ a b, u.know = a ++ (r.id, L.prog.about r.q) :: b ∧ (t.id, L.prog.about t.q) ∈ a ∧ ∃ j ∈ L.prog.ins t.q, j ∈ L.prog.ins r.q
include A st f sg
theorem base_mid (p : PlayOn U G (CutP G dust Room tk) z) (m : Mid U G z w) : .consent ∉ w.alarm ∧ ∀ h ∈ w.hosts, PressSources.BF S U G tk w h := by
  obtain ⟨r, wi⟩ := Op.rest_mid A.Λ (PressSources.plugJ A.Λ (consP A.Λ A.qu A.sa) id) f m; refine ⟨r.gl.1, fun h mh => ?_⟩
  have I := p.iv (A := False) (T := fun i x => ∀ a lg v, x = .pay a false lg v → tk i → lg = false) fun _ _ c => ⟨nofun, by rintro _ (rfl | ⟨_, _, _, rfl⟩); exact c; exact fun a lg v e t => (c.2 a lg v e t).1⟩
  obtain ⟨n, mn⟩ := mem_iff_getElem?.1 mh; obtain ⟨V, j, kc, ji⟩ := r.hosts h (.inr ⟨n, nofun, mn⟩)
  obtain ⟨a, b, c, d, e, x, y⟩ := PressSources.bf_part A.Λ A.Sg A.O A.Nm A.Ga A.H A.X st f sg m mh (m.pure (Q := fun s : L.prog.St => 1000 * s.2.s.ok ≤ s.2.s.seen) PressSources.ok_pure.1 PressSources.ok_pure.2 f h (mem_append_left _ mh)) (PressSources.bf_job j ji)
  exact ⟨a, b, c, d, e, x, y, fun _ _ _ _ _ _ _ => PressSources.bf_old A.Λ A.sa (by exact fun k => k.1) r wi, fun i _ _ _ t u => I.ac i _ (m.le.act u) _ _ _ rfl t, PressSources.bf_nay A.fl j ji kc r.gl.2⟩
variable [Nonempty E.K]
/-- LIVE's debt for one pool payment: first form in a fair blocks, then one every 2a/3 at a rising fee, whatever else is played -/
theorem pay_on (tt : ∀ i, tk i → A.Y.tk i) (p : PlayOn U G (CutP G dust Room tk) w) (ld : Leads w A.X.Fine) {h a} (m : h ∈ w.hosts) (e : h.ln.edit = false) (u : a ∈ h.armed) (t : tk a.id) (pl : HushGames.Pool w a.id) (ca : ∀ e ∈ a.owe, calm e) : HushGames.liveD G w h a := by
  have : Nonempty (syncS A.H A.X st).K := ‹_›; have Q := A.q f sg
  have one : h.grp = none := by
    obtain ⟨n, mn⟩ := mem_iff_getElem?.1 m; obtain ⟨V, j, -⟩ := (Plug.rest (p := keysP A.Λ) A.Λ f p.play).hosts h (.inr ⟨n, nofun, mn⟩)
    cases e : h.grp; rfl; obtain ⟨x, u, -⟩ := j.own.own.2 (show h.grp.isSome = true by simp [e]); simpa [sg] using h.e.mem u
  refine HushGames.live_pay (O := PressSources.oweS A.Λ.C A.Λ.P A.Y A.H A.O st A.gp tk tt) f A.Λ.uq (fun _ => keyedS Q A.H A.X st A.pc (nf_of sg).fd) (fun _ _ => base_mid A st f sg) (fun κ w x v z pw pz c a cw m m' _ ih => ?_) p ld m one e u t pl fun e o => (congrFun A.cm e).mpr (ca e o)
  cases x <;> try first | exact c | trivial
  rename_i i b sure co; cases b; rotate_left; exact ⟨c.1, fun h x _ _ _ t q => absurd (by revert q; split; exact id; simp [HushGames.Pool, HushGames.tell]) (c.2 t)⟩
  refine ⟨c.1, fun h x mh s e => ?_⟩; cases e; intro n0 u tk ⟨y, lg, d, t⟩; rename_i x; have ac : u.acts[n0]? = some x := by simp [u, n0, HushGames.tell]
  cases ac.symm.trans t; obtain ⟨rfl, c⟩ := c.2 _ _ _ rfl tk
  refine ⟨HushGames.clean_new f pw.play (base_mid A st f sg pz m).1 rfl, fun en o => ?_⟩; have pn := c h mh s.2 (Option.isSome_iff_exists.2 ⟨en, o⟩)
  have g0 : (HushGames.slp u h).grp = none ∧ (HushGames.slp u h).on = h.on ∧ (HushGames.slp u h).beat = h.beat := by unfold HushGames.slp; split <;> exact ⟨s.1, rfl, rfl⟩
  have o0 : 0 ∈ h.on ∧ 0 < h.beat := by
    have := (Op.debt_new pn.1 g0.1 o).1; simp only [HushGames.Host.ready, HushGames.Host.able, HushGames.Host.g, g0, Bool.and_eq_true] at this; exact ⟨by simpa using this.1.1.1.1.1.1.1.2, by simpa using this.1.1.1.1.2⟩
  have w0 : h.who G 0 = some h.own := by simp [HushGames.Host.who, HushGames.Host.g, s.1]
  simp only [HushGames.move, mh, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, HushGames.grd, Bool.and_eq_true, Sum.elim_inl] at a; obtain ⟨_, q, _, -, rfl⟩ := a
  have go : HushGames.Go U G w u := ((HushGames.Go.refl (U := U) (E := G)).soft { w with acts := w.acts ++ [_] } (HushGames.st_new fun t m => mem_singleton.1 m ▸ q.1.2) (c := prefix_append ..)).soft _ (HushGames.Fr.st .of)
  obtain ⟨n, po, -⟩ := ((ih.same u).hosts i h mh).2.2 s.2
  exact Op.opens_mid A.Λ A.O A.H A.B A.Sg A.Nm st f sg (m.go go ((HushGames.feed_fm ..).le.trans m'.le)) m'.le mh po s.1 cw ac (by split; exact .inr (mem_filter.2 ⟨o0.1, by simp [w0]⟩); exact .inl rfl)
    (((play_iq (Φ := .no) Q pw.play).card Q (play_kw Q pw.play) mh o0.2 o0.1 w0).1 s.1) pn en o
/-- inside Cut, LIVE rings only when a request takes a locked input by one of the four events of Took -/
theorem live_on (tt : ∀ i, A.Y.tk i) (p : PlayOn U G (Cut G dust Room calm) w) (ld : Leads w A.X.Fine) (t : .live ∈ w.alarm) : ∃ u ∈ w.recs, u.use = true ∧ ∃ r ∈ w.recs, Took True w w u r := by
  have tw {w} (p : PlayOn U G (Cut G dust Room calm) w) (ld : Leads w A.X.Fine) : HushGames.PlugPrims.Play U G True w := by
    induction p with
    | nil => exact .nil
    | @cons _ _ w p c t hs i =>
      obtain ⟨_, _, -, -, m0, -⟩ := HushGames.step_mid p.play t hs; refine (i (ld.le m0.le)).cons (by rintro - _ _ _ _ rfl; exact nomatch c.1) t hs (all_eq_true.2 fun h m => ?_); have p := p.cons c t hs; have I := cut_iv p; have e := I.hs trivial h (mem_append_left _ m)
      refine HushGames.liveOk_of (screenS (A.q f sg) A.H A.X st A.Λ.uq A.pc (nf_of sg).fd p.play ld m e) (roster_of (A.q f sg) A.pc (nf_of sg).fd p.play m) fun a u => ?_; cases x : w.pay a.id
      · exact addrS (A.q f sg) A.H A.X st A.Λ.uq A.pc (nf_of sg).fd (by simp [sg]) p.play ld m e u x
      have pl : HushGames.Pool w a.id := by
        unfold World.pay at x; split at x <;> cases x; rename_i x; have := I.ac _ _ x; simp only [HushGames.Act.short, Bool.and_eq_true, Bool.not_eq_true'] at this; exact ⟨_, _, _, this.1 ▸ x⟩
      exact pay_on A st f sg (fun i _ => tt i) (p.mono fun _ _ => (·.2.1)) ld m e u trivial pl (c.2.2 _ t h m a u pl)
  obtain ⟨u, u1, u2, ⟨_, _, _, a, -⟩ | a⟩ := live_ask A.Λ A.Sg A.O A.Nm A.Lk f (tw p ld) t
  · simpa [HushGames.Act.short] using (cut_iv p).ac _ _ a
  · exact ⟨u, u1, u2, a⟩
/-- LIVE is silent inside Cut if no hostile host names an asked txid, no payment request is refused, and no payment is met twice -/
theorem live_quiet (tt : ∀ i, A.Y.tk i) (p : PlayOn U G (Cut G dust Room calm) w) (ld : Leads w A.X.Fine) (nl : ∀ y ∈ w.recs, y.lie = true → ∀ j, w.asked j (L.prog.about y.q) = false) (nr : ∀ j, ¬Rf w j) (nt : ¬Twice w) : .live ∉ w.alarm := fun t => by
  obtain ⟨u, u1, -, r, r1, k⟩ := live_on A st f sg tt p ld t; have ⟨a, _, b, _, _, _, ⟨_, _, fk, _⟩, c⟩ := k
  rcases c with ⟨y, y1, y2, y3, _, _, _, y4⟩ | ⟨_, -, -, -, (⟨x, x1, x2⟩ | ⟨c, d, e, t, t1, -, t2⟩) | ⟨j, x, n, x1, x2⟩ | c⟩
  · have := nl y y1 (Bool.of_not_eq_false fun o => nomatch y2.symm.trans (((PressSources.plugJ A.Λ (consP A.Λ A.qu A.sa) id).play A.Λ f p.play).2 y y1 o _ _ _ y4).1) r.id
    exact nomatch this.symm.trans (any_eq_true.2 ⟨r, r1, by simp [a, y3]⟩)
  · exact x1 (congrArg (·.2) (fk trivial _ x2 _ b rfl))
  · exact nt ⟨u, u1, r, r1, k, t, t1, c, d, e, t2⟩
  · have go := ((plugO (A := False) A.Λ A.Sg A.O A.Nm (keysP A.Λ) nofun).play A.Λ f p.play).2; obtain ⟨y, ln, lg, v, s⟩ := PressSources.asked_act A.Λ go p.play.acts x1
    have := (cut_iv p).ac _ _ s; simp only [HushGames.Act.short, Bool.and_eq_true, Bool.not_eq_true'] at this; cases this.1; exact n (PressSources.one_act A.Λ A.Ga go p.play.acts (p.play.acts _ _ s) x1 x2)
  · exact nr _ c
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.pay_on
#print axioms LedgerRules.ConsentProgram.live_quiet
