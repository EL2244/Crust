import WalletProgram.LiveScreenEnd
import WalletProgram.LiveOpens
import WalletProgram.SinglePoolPlan
import WalletProgram.LivePlanLaws
/-! LawB on the recursive design: rd, new, tag, dev proved; Can, Fresh, Nz stay premises. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
variable {cf : Conf} {X : Xt} {st : Bool}
variable (cf X) in
/-- not long; its strings are current; any 64 notes of the account fit the history rows together -/
def RoomK (k : (netW cf X).Key) (c : List OnceLinks.Blk) (a : Pay W) (lg : Bool) : Prop := ((lg = false ∧ a.cap < 2 ^ 63 ∧ a.till < 2 ^ 32) ∧ ∀ s ∈ a.strs, OnceLinks.cur (setup cf X) c.length s = true) ∧ ∀ l, l <+ ((HushGames.credit (N := netW cf X) k 0 c).filter (·.1.kind == 0)).map (·.2) → l.length ≤ 64 → (netK cf.d).fitsH l c.length = true
/-- if there is a lane act: no planned coin has id 0 (ids are hash values). Empty under liveCut. -/
def Nz (U : Univ (linkK cf X st).prog) : Prop := ∀ {i y lg v k p}, U.act i (.pay y true lg v) → U.plan k p → ∀ z ∈ Pl.sec p, 0 ∉ z.ins.map (·.id)
theorem lane_quo {cc o k l x i pl co p} (h : buildPlan cf cc o k l x i pl co = some p) (e : x.kind = .lane) : p.quo = none := by
  simp only [buildPlan, e, beq_self_eq_true, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, -, _, -, _, -, rfl⟩ := h; rfl
variable {pk h} (r : Set cf X pk h) (L : LiveOk cf X) (sl : SlhOk FixedLane.prim) (al : X.b0.alg < 256) {G} {U : Univ (linkK cf X true).prog} {Y a} (I : U.In Y) (g : OnceLinks.Good (setup cf X) a) (sm : (meanF cf X true Y).Sub a)
include r L sl al I g sm
theorem lawB_K (lf : cf.life = {}) (s0 : cf.d.sp = 0) {Z : ConsentProgram.LawEg _ U} {dust Room} (cn : ConsentProgram.Op.Can (readK cf X true) G Z dust Room) (fs : ConsentProgram.Op.Fresh (readK cf X true) G Z) (nz : Nz U) : ConsentProgram.Op.LawB (readK cf X true) G Z dust Room where
  rd _ _ _ _ _ := rfl
  can := @cn
  fresh := @fs
  tag := law_tag
  new _ s e p f m := by have := law_new r.fitH lf r.eo s0 (by rw [r.cap]; decide) s.host e (s.view ▸ ConsentProgram.Op.held_has p) (by rw [← s.view]; exact f) (by rw [← s.view]; simpa using m); rwa [← s.view] at this
  dev := fun {c k p u d j o rd _ _ ln _ _ _ _ _ _ _ _ _} ua is b one pn cd ac _ => ⟨fun w m co _ => by
    have O := r.dok; have pn' := pn; obtain ⟨_, hs, s, ⟨C, mc, rfl⟩, ⟨q, mq, rfl⟩, -⟩ := pn
    have h0 := (build_sane b).1; obtain ⟨rfl, -, -, -, A, ka, kd⟩ := build_act h0; obtain ⟨n, at'⟩ := card_at O (cd.imp_right And.left); have lt := (List.getElem?_eq_some_iff.1 ka).1; rw [ac] at at'; cases ka.symm.trans (at' lt)
    have sg : d.c.single = true := Decidable.byContradiction fun e => by have : (if (cf.for c.grp c.born).n == 1 && !d.c.single then 999 else cdAcct d) = q.plan.act.acct := ac; rw [one, Bool.eq_false_iff.2 e] at this; change 999 = _ at this; omega
    obtain ⟨_, _, _, dr⟩ := (cd.resolve_left fun ⟨_, f, _⟩ => by obtain ⟨-, -, _, -, e, -⟩ := fit_spec f; rw [e] at sg; cases sg).2
    have z : ∀ z ∈ q.plan.sec, 0 ∉ z.ins.map (·.id) := by
      cases ln; rotate_left; exact nz ua pn'
      obtain ⟨z, az, _, _, _, ez⟩ := is_act is; have kz : q.plan.act.kind ≠ .lane ∧ q.plan.act.kind ≠ .deposit := by
        rw [ez]; simp only [actK, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at az; obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := az; simp only [Bool.false_eq_true, ite_false]; split <;> simp
      obtain ⟨-, B, _, _, ak, es, eq, -, -, -, _, -, -, sh⟩ := kd.resolve_left (kz.1 ·.1); simp only [Bq.shows, Bool.and_eq_true, Option.all_eq_true, beq_iff_eq, beq_eq_false_iff_ne.2 kz.2, ← es] at sh
      exact fun z n => by rw [List.isEmpty_iff.1 (sh.2.2 z n).1.1]; nofun
    have qu : q.plan.quo = none := kd.elim (lane_quo h0 ·.1) fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ => (x1_eq h0 e).2.2 r.eo s0
    obtain ⟨pg, v, l, t, e, rd0, -⟩ := pay_live O r.dq r.off L sl al g.nc dr.1 b ka (fun _ i => sm.D (mem_flatMap.2 ⟨_, I.st s, mem_flatMap.2 ⟨C, Option.mem_toList.2 mc, mem_flatMap.2 ⟨q, mq, mem_flatMap.2 ⟨_, mem_of_getElem? ka, i⟩⟩⟩⟩))
      (by rw [qu]; rfl) (fun y n => ⟨fun e => (nomatch sg.symm.trans e), z y n⟩) _ m none j o rd co
    exact ⟨_, t, e, rd0⟩, press_tags none j o k p rd d⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawB_K
