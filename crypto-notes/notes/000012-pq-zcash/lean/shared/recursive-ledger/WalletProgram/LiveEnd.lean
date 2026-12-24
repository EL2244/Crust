import WalletProgram.LiveStreaming
import WalletProgram.DebtLaw
import WalletProgram.FreshPlans
import WalletProgram.MinerCut
import WalletProgram.ActCoverage
/-! The end of LIVE on the recursive design: streaming host, single accounts, runs along the cut. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N} {E : Env N}
theorem acts_pre {w v : World P} {m} (s : step E w m = some v) : w.acts <+: v.acts := by
  obtain ⟨u, _, h, rfl⟩ := step_inv s; rw [ring_eq.2.1]
  cases m <;> simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, grd] at h
  case act a _ _ => obtain ⟨_, _, x, e, _, g, _, _, rfl⟩ := h; rw [fr_feed.ac]; split <;> simp [tell]
  case press => subst h; exact answer_le.acts
  all_goals (repeat' (first | subst h | obtain ⟨_, h⟩ := h)) <;> simp [fr_feed.ac, fr_close.ac, fr_put.ac, acts_pass, mine_eq.2.1, tell]
theorem acts_pres : ∀ (ms : List (Move P)) {w v : World P}, ms.foldlM (step E) w = some v → w.acts <+: v.acts
  | [], _, _, h => by cases h; exact prefix_rfl
  | m :: l, _, _, h => by obtain ⟨u, a, b⟩ := Option.bind_eq_some_iff.1 h; exact (acts_pre a).trans (acts_pres l b)
theorem act_end {ms : List (Move P)} {v i a} (u : run E ms = some v) (h : (Univ.of E ms).act i a) : v.acts[i]? = some a := by
  obtain ⟨w, ⟨l, ⟨t, rfl⟩, r⟩, m⟩ := h; unfold run at u r; rw [foldlM_append, r] at u; obtain ⟨_, e⟩ := acts_pres t u
  rw [← e, getElem?_append_left (List.getElem?_eq_some_iff.1 m).1]; exact m
end LedgerRules.HushGames
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {pk h} (r : Set cf X pk h)
def Set.payC (G : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X true).prog) : Cs :=
  .join [r.allC true G Y, r.liveC G Y, r.debtC G Y, honC cf X r.F (hons G Y) Y.blk, ridC cf X true Y, r.freshC Y]
/-- Hypotheses on the run's objects, not proved on the recursive design: Build answers on a covering pick; the prover succeeds; one-time keys are no seed's; no two acts share a txid, also among the files that an act and a coin of the run would add -/
structure Assumed (tk : Nat → Prop) (dust : Nat) (Room) (G) (U : Univ (linkK cf X true).prog) (Y : Lst (linkK cf X true).prog) (En : ConsentProgram.LawEg (linkK cf X true) U) : Prop where
  (total : Total U G En dust Room) (prover : Prover U G En tk) (tmp : Tmp cf X true G U) (once : ¬Twice true (ConsentProgram.Op.wider U Y)) (nz : Nz U)
theorem lawsLive (D : Dials cf X h) (s0 : cf.d.sp = 0) (fin : cf.fin ≤ 127) {tk dust Room G ms w} (f : G.wf) (l : ms.length < 2 ^ 32) (room : ms.length + 2 < 2 ^ cf.d.P.dH)
    (u : run (P := (linkK cf X true).prog) G ms = some w) (A : ∀ far, Assumed tk dust Room G (.of G ms) (.of G ms) (lawE_K r.toFit fin far)) (n : ¬(netW cf X).clash (r.payC G (.of G ms)).list) :
    ∃ B : ConsentProgram.LawsLive (readK cf X true) (.of G ms) G dust Room (calmK cf), B.X.Fine = Reads cf X ∧ B.Y.tk = tk := by
  have O := r.dok; have tg t := (r.quadSetup.tie.tg t).a; have i := of_in G ms; have bo := r.both true f l u; have gL := r.lawL true; have gF := gives_fars (st := true) r.toFit
  have gK := lawK_gives (st := true) O r.dq r.off r.pg.la r.ek tg r.at; have gQ := lawQ1_gives (st := true) O r.dq r.off r.at tg; have gD := lawD_gives r D
  have g := good_of (by rw [O.z]; rfl) (Cs.Wf.join (by simp [bo.1, gD.1, honC_wf r.fitH, ridC_wf, r.freshC_wf G]; exact .join (by simp [gL.1, gF.1, gK.1, gQ.1]))) n
  have s {x} (m) := Cs.Sub.of_join (l := _) (a := x) (b := r.payC G (.of G ms)) .rfl m
  have sa := s (.head _); have sl := s (.tail _ (.head _)); have sd := s (.tail _ (.tail _ (.head _))); obtain ⟨B⟩ := bo.2 _ sa g; have s1 := sa.of_join (.tail _ (.tail _ (.head _))); have s2 := sa.of_join (.tail _ (.tail _ (.tail _ (.head _))))
  have far : Fars (.of G ms) := gF.2 G ms _ f (sl.of_join (by simp)) g; have A := A far; obtain ⟨Y, e, et⟩ := gD.2 G ms _ f sd g (fun c x => by have := ch_len c x; omega) A.tmp _ _ A.prover
  have lt {j a} (x : (Univ.of G ms).act j a) := Nat.lt_trans (act_lt x) l
  have Lk : ConsentProgram.LawLk (readK cf X true) (.of G ms) G fun _ _ _ => False := ⟨fun a => law_aid_inj (lt a), fun _ is b _ c ac d => law_tillL (cf := cf) (o := oraK cf ⟨false, [], [], none⟩ [] [] false) (dqs O r.dq none) r.key
      (fun j a => (congrArg _ (O.num j (by rw [r.cap] at a; omega))).trans (W4.toNat_ofNat (by rw [r.cap] at a; omega))) D.ck.mono is b c ac d, fun h _ p _ u m y => law_spentL r.fitH r.fitP i s1 s2 g (s (.tail _ (.tail _ (.tail _ (.head _))))) h p u m (hon_mem i y), fun _ _ _ _ _ _ _ x => x.elim⟩
  have Ga : ConsentProgram.PressSources.LawGa (L := linkK cf X true) (.of G ms) := ⟨fun a is b p a' is' b' p' e => Classical.byContradiction fun z => A.once ⟨_, _, _, _, ConsentProgram.Op.wide_old p, ConsentProgram.Op.wide_old p', e, (law_pool 0 is b).1, by
      rw [built_act b, built_act b']; exact fun y => z (law_aid_inj (lt a) ((lawP_aid is').1.symm.trans (y.symm.trans (lawP_aid is).1)))⟩, fun a b => Option.some.inj ((act_end u a).symm.trans (act_end u b)), law_tag, press_tags⟩
  exact ⟨⟨B.Λ, B.s, B.o, B.n, ConsentProgram.LawG.quo B.g, fun _ _ => rfl, Lk, lawH_K r.toFit r.time, lawE_K r.toFit fin far, gQ.2 G ms _ f (sl.of_join (by simp)) g, lawB_K r D.lo D.sl D.al i g (sd.of_join (by simp)) D.ck.life s0 (law_can r.fitH i s1 g r.tab r.mem D.ck.mono D.ck.life ⟨D.ck.g, D.ck.d⟩ A.total)
    (fresh_K r i g (s (by simp)) lt (ConsentProgram.Op.named_of B.Λ (ConsentProgram.LawG.quo B.g) (fun _ _ => rfl) f) A.once) A.nz, Y, e, Ga,
    fun p p' ⟨_, a, b⟩ ⟨_, a', b'⟩ e => law_file i (s (by simp)) g p a p' a' (b.symm.trans (e.trans b')), (by decide : 7 ≤ 600)⟩, rfl, et⟩
variable (cf X) in
/-- room for the payment of a followed act -/
def RoomT (U : Univ (linkK cf X true).prog) (tk : Nat → Prop) (k : (netW cf X).Key) (c : List OnceLinks.Blk) (a : Pay W) (lg : Bool) : Prop := RoomK cf X k c a lg ∧ ∃ i v, tk i ∧ U.act i (.pay a false lg v)
/-- what the ends give: debts of followed acts (tk) are met; along the whole cut LIVE rings only by an event of Took -/
def Paid (fin : cf.fin ≤ 127) (G : HushGames.Env (netW cf X)) (ms : List (Move (linkK cf X true).prog)) (w : World (linkK cf X true).prog) : Prop := let Rm := RoomT cf X (.of G ms)
  let A tk := ∀ far, Assumed tk 0 (Rm tk) G (.of G ms) (.of G ms) (lawE_K r.toFit fin far)
  (∀ tk, A tk → Along G (ConsentProgram.CutP G 0 (Rm tk) tk) ms → ∀ x ∈ w.hosts, x.ln.edit = false → ∀ a ∈ x.armed, tk a.id → Pool w a.id → (∀ e ∈ a.owe, calmK cf e) → liveD G w x a) ∧
  (A (fun _ => True) → Along G (ConsentProgram.Cut G 0 (Rm fun _ => True) (calmK cf)) ms → (.live ∈ w.alarm → ∃ u ∈ w.recs, u.use = true ∧ ∃ r ∈ w.recs, ConsentProgram.Took True w w u r) ∧
    ((∀ y ∈ w.recs, y.lie = true → ∀ j, w.asked j ((linkK cf X true).prog.about y.q) = false) → (∀ j, ¬ConsentProgram.Rf w j) → ¬ConsentProgram.Twice w → .live ∉ w.alarm))
theorem pay_end (D : Dials cf X h) (s0 : cf.d.sp = 0) (fin : cf.fin ≤ 127) {G ms w} (f : G.wf) (sg : G.grps = []) (l : ms.length < 2 ^ 32) (room : ms.length + 2 < 2 ^ cf.d.P.dH)
    (u : run (P := (linkK cf X true).prog) G ms = some w) (ld : Leads w (Words cf)) (n : ¬(netW cf X).clash (r.payC G (.of G ms)).list) : Paid r fin G ms w := by
  replace ld := leads_word r f u ld; have : Nonempty (env cf true).K := ⟨([] : Ks)⟩; have p {C} (c : Along G C ms) : PlayOn (.of G ms) G C w := playOn_of c ms.reverse (by simp) (by simpa using u)
  exact ⟨fun _ A c _ m d _ => let ⟨B, e, t⟩ := lawsLive r D s0 fin f l room u A n; ConsentProgram.pay_on B rfl f sg (fun i => (congrFun t i).mpr) (p c) (e ▸ ld) m d,
    fun A c => let ⟨B, e, t⟩ := lawsLive r D s0 fin f l room u A n; ⟨ConsentProgram.live_on B rfl f sg (fun i => (congrFun t i).mpr trivial) (p c) (e ▸ ld), ConsentProgram.live_quiet B rfl f sg (fun i => (congrFun t i).mpr trivial) (p c) (e ▸ ld)⟩⟩
/-- on the standard configuration -/
theorem pay_B {R} (pin as) (p : Ports) (b : ∀ y, FixedLane.br y = 1) (sl : SlhOk FixedLane.prim) : let cf := cfB (13, 8, R) pin as; let X := xB (13, 8, R) pin as; let r := setB (13, 8, R) pin as p
    cf.life = {} ∧ 0 < cf.m ∧ 0 < cf.scale → ∀ {G ms w}, G.wf → G.grps = [] → ms.length + 2 < 2 ^ 32 → run (P := (linkK cf X true).prog) G ms = some w → Leads w (Words cf) →
    ¬(netW cf X).clash (r.payC G (.of G ms)).list → Paid r (by decide : 100 ≤ 127) G ms w :=
  fun a _ _ _ f sg l => pay_end _ (dialsB pin as p b sl a) rfl _ f sg (by omega) l
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.pay_end
#print axioms WalletNet.PlanLaws.pay_B
