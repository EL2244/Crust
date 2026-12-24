import WalletProgram.UserApproval
import WalletProgram.HostKeys
/-! An honest device answers a built plan; its screen reads; the host keeps the answer. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.SingleDevice LedgerRules.ChainCircuits.DevicePress LedgerRules.Safe
variable {S : Setup}
theorem hB_iff {H t l w} : hB H (fun _ => true) t l = some w ↔ (∀ u ∈ l, u < 2 ^ 256) ∧ w = (H (216 + t) (l.map .ofNat)).toNat := by
  simp only [hB, Bool.and_true, all_eq_true, decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq]; exact and_congr_right fun _ => eq_comm
theorem all_some {α β} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∃ r, l.mapM f = some r
  | [], _ => ⟨_, rfl⟩
  | a :: _, h => by obtain ⟨_, u⟩ := Option.isSome_iff_exists.1 (h a (.head _)); obtain ⟨_, v⟩ := all_some fun b m => h b (.tail _ m); exact ⟨_, by rw [mapM_cons, u, v]; rfl⟩
theorem vO_le (p) : ∀ l : List (Lane.Out Nat), Lane.vO (l.filter p) ≤ Lane.vO l
  | [] => Nat.le_refl _ | a :: l => by have := vO_le p l; rw [filter_cons]; split <;> simp only [Lane.vO, map_cons, sum_cons] at * <;> omega
theorem lim_ok {x : Ac} (o : x.Ok S) {P} : DefaultFormat.lim S.o P S.T.tab x.c = true := by
  rw [DefaultFormat.lim]; cases s : x.c.single; simp; obtain ⟨-, -, -, i, u, v⟩ := o.one s; exact Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨i, mem_range.2 u, beq_iff_eq.2 v.symm⟩))
variable (O : OkSetup S)
include O
theorem dig_lt {z : Sec Bytes} (d : (z.dig S.c).isSome) : z.vin < 2 ^ 256 ∧ z.exp < 2 ^ 256 ∧ (∀ q ∈ z.outs, ∀ u ∈ [q.kind, q.v, q.d, q.w], u < 2 ^ 256) ∧
    ∀ y m v l, S.c.branch y < 2 ^ 256 → v.natAbs < 2 ^ 256 → l < 2 ^ 256 → (laneMsg S.c y z m v l).isSome := by
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 d; have e' := e; have hh := O.lane.2.1; have nm := O.size.1
  simp only [Sec.dig, Lane.hMu, Lane.muOf, Option.bind_eq_some_iff] at e; obtain ⟨_, ⟨_, e1, os, e3, _, e4, _, e5, e6⟩, -⟩ := e
  have f5 := (hB_iff.1 (hh ▸ e5)); have f6 := (hB_iff.1 (hh ▸ e6)).1; simp only [nm, id, forall_mem_cons] at f5 f6
  refine ⟨f5.1.1, f6.2.2.1, ?_, fun y m v l a b c => ?_⟩
  · clear * - e3 hh nm; generalize z.outs = l at e3; induction l generalizing os with
    | nil => nofun
    | cons q _ i => simp only [Lane.hAll, Option.bind_eq_some_iff, Lane.hOut, hh, hB_iff, nm, id] at e3; obtain ⟨_, u, _, v, -⟩ := e3; exact forall_mem_cons.2 ⟨u.1, i _ v⟩
  · have cx : z.ctx S.c y m = some (hN S.net 16 [S.c.branch y, z.memo, S.c.up m]) := by rw [Sec.ctx, hh]; exact hB_iff.2 ⟨by simp [a, f6.2.2.2.1, O.lane.2.2.1, W4.toNat_lt, -Nat.reducePow], rfl⟩
    simp only [laneMsg, e', cx, Sec.tx, Lane.Tx.eff, Lane.hMu, Lane.muOf, Option.bind_some, e1, e3, e4, e5, Option.getD_some]
    rw [hh, hB_iff.2 ⟨by simp [nm, f6.2.2.1, f5.2, W4.toNat_lt, hN_lt, -Nat.reducePow]; omega, rfl⟩, Option.bind_some, hB_iff.2 ⟨lt2 (W4.toNat_lt _) c, rfl⟩]; rfl
/-- what a section needs for the lane's press -/
structure LqOk (S : Setup) (x : Ac) (v : Int) (l : Lq) : Prop where
  (nz : x.zk ≠ []) (z : l.z = some x.tx) (mm : l.mm = []) (memo : l.x.memo = 0) (rnd : l.rnd.length = 16) (ks : ∀ i ∈ l.ks, i = 0) (one : l.ks.length ≤ 1)
  (dig : (l.x.dig S.c).isSome) (exp : l.x.exp ≠ 0) (val : Lane.vO l.x.outs ≤ l.x.vin + v ∧ v.natAbs < 2 ^ 64 ∧ (v ≤ 0 ∨ l.x.vin = 0))
  few : l.x.outs.length ≤ (l.x.outs.filter (!(view S.net S.o x.tx (x.vr S)).own S.net ·)).length + 2
def Fit (s : TransparentLane.Scr) : Prop := (∀ u ∈ [s.vin, s.kept, s.exp, s.rest.toNat], u < 2 ^ 256) ∧ (∀ f ∈ s.leaf, f.1 < 2 ^ 256 ∧ f.2 = 0) ∧ (∀ q ∈ s.named ++ s.marked, ∀ u ∈ [q.kind, q.v, q.d, q.w], u < 2 ^ 256) ∧ 0 ≤ s.rest
variable {x : Ac} (o : x.Ok S) {b : Branch W4} (d : b.d = S.b0.d)
include o d
theorem run_live {v l} (k : LqOk S x v l) (br : S.c.branch l.y < 2 ^ 256) (m cl) : ∃ s, l.run S.net S.o S.T S.c x.s.toNat b x.c (x.c.tag S.o S.b0.d (sd S x.s)) v m cl = some s ∧ Fit s.1 := by
  obtain ⟨n, -, -, pl⟩ := o.z k.nz; obtain ⟨d1, d2, d3, d4⟩ := dig_lt O k.dig; have vl := k.val; have := x.c.t.toNat_lt
  have t : l.text S.net S.o x.s.toNat b x.c (x.c.tag S.o S.b0.d (sd S x.s)) = some x.tx := by
    rw [Lq.text, text, k.z, d, Card.ok, sd, beq_self_eq_true, Bool.or_true]; cases e : x.c.single
    · have := (o.many e).2.2.2; rw [ite_eq_right k.nz] at this; simp [this.2, ← this.1, Option.filter, pl, Text.less, n, laneKey]
    · obtain ⟨a1, a2, -⟩ := o.one e; obtain ⟨w, f⟩ := length_eq_one_iff.1 (n.trans a2); rw [f] at pl; rw [Ac.tx, f, ← mem_singleton.1 (mem_of_getElem? pl), Ac.lk, Ac.lb, a1, a2]; rfl
  obtain ⟨ls, e1⟩ := all_some (l := l.ks) (f := fun i => (view S.net S.o x.tx (x.vr S)).leaves[i]?.map (lw S.net)) fun i u => by
    cases k.ks i u; rfl
  obtain ⟨gs, e2⟩ := all_some (l := m.toList.flatMap fun m => ls.map (m, ·)) (f := fun (m, a) => (laneMsg S.c l.y l.x m v a).map (a, ·)) fun a u => by
    obtain ⟨_, -, u⟩ := mem_flatMap.1 u; obtain ⟨w, u', rfl⟩ := mem_map.1 u; obtain ⟨i, j, e⟩ := mapM_back e1 w u'; rw [Option.isSome_map]
    exact d4 _ _ _ _ br (by omega) (by cases k.ks i j; cases e; exact hN_lt)
  refine ⟨_, Option.bind_eq_some_iff.2 ⟨_, t, Option.filter_eq_some_iff.2 ⟨Option.bind_eq_some_iff.2 ⟨(), gd.2 (by simpa [k.exp, vl.1] using k.one), Option.bind_eq_some_iff.2 ⟨_, e1, Option.bind_eq_some_iff.2 ⟨_, e2, rfl⟩⟩⟩,
    by simpa [k.nz, k.mm, k.memo, Ac.vr, sd] using k.few⟩⟩, ?_, fun f u => ?_, fun q u => d3 q ?_, by dsimp only; omega⟩
  · simp only [forall_mem_cons]; exact ⟨d1, Nat.lt_of_le_of_lt (vO_le ..) (by omega), d2, by omega, nofun⟩
  · obtain ⟨i, j, e⟩ := mem_filterMap.1 u; cases k.ks i j; cases e; exact ⟨by dsimp only; omega, rfl⟩
  · simp only [TransparentLane.marks, mem_append, mem_filter] at u; rcases u with u | u | u <;> exact u.1
omit O o d in
theorem fit_of {kd hd ps dg tl} {ln : Option (TransparentLane.Scr × Bytes)} (k : kd < 2 ^ 256) (t : ∀ u ∈ tl, u < 2 ^ 256) (f : ∀ y ∈ ln, Fit y.1) : Screen.fit ⟨kd, hd, ps, ln, tl, dg⟩ = true := by
  simp only [Screen.fit, Screen.rows, show 256 ^ 32 = 2 ^ 256 by decide, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, forall_mem_cons, forall_mem_map, forall_mem_flatMap, Option.all_eq_true, Option.mem_toList, W4.toNat_lt]
  exact ⟨⟨⟨k, trivial, fun _ _ => trivial⟩, t, fun y m => by simpa only [forall_mem_cons] using (f y m).1, fun y m u n => ⟨((f y m).2.1 u n).1, ((f y m).2.1 u n).2 ▸ Nat.two_pow_pos _, nofun⟩,
    fun y m q n => by simpa only [forall_mem_cons] using (f y m).2.2.1 q (mem_append_left _ n), fun y m q n => by simpa only [forall_mem_cons] using (f y m).2.2.1 q (mem_append_right _ n), nofun⟩, fun y m => (f y m).2.2.2⟩
/-- the device's entry test -/
theorem dev_live {occ br A} (mb : S.T.at? br = some b) (al : algOf x.c = b.alg) (v) (k : ∀ l ∈ A.lq, LqOk S x v l ∧ S.c.branch l.y = br.toNat) (en) (e : en = x.c.tag S.o S.b0.d (sd S x.s))
    (h : (∃ l, A = .lane x.c en l ∧ v = 0) ∨ ∃ ys q l t, A = .press x.c en ys q l ∧ v = toInt q.hd.vbal ∧ br = q.hd.branch ∧ SingleDevice.pool S.net S.o S.T S.c occ x.s.toNat x.c en ys q l = some t) :
    ∃ g ps ls, dv S occ x.s (br, A) = some (g, .sigs ps ls) ∧ g.fit = true ∧ ∀ y ∈ g.lane, Fit y.1 := by
  have bl := br.toNat_lt; have tl {l} (m : l ∈ A.lq) : ∀ u ∈ l.told S.c, u < 2 ^ 256 := forall_mem_singleton.2 (by rw [(k l m).2]; omega)
  have rn {l} (m : l ∈ A.lq) := run_live O o d (k l m).1 (tl m _ (.head _))
  have rt : (!x.c.single || x.c.root == root S.o DomainTagNumber.kn b.d [S.o.H DomainTagNumber.kl [(KL S (x.seed S)).1, (KL S (x.seed S)).2]]) = true := by
    cases s : x.c.single; rfl; obtain ⟨w, f⟩ := length_eq_one_iff.1 (o.n.trans (o.one s).2.1); have u := o.own; rw [o.root, d, Ac.quo, Quo.lv, f]; rw [f] at u; rw [← mem_singleton.1 (mem_of_getElem? u)]; simp
  have lq : A.lq.all (fun l => S.c.branch l.y == br.toNat && l.rnd.length == 16) = true := (Option.all_eq_true ..).2 fun l m => by simp [(k l m).2, (k l m).1.rnd]
  subst e; rcases h with ⟨l, rfl, rfl⟩ | ⟨ys, q, l, t, rfl, rfl, rfl, p⟩
  · obtain ⟨s, r, f⟩ := rn rfl (some (l.x.head S.c).1) false
    refine ⟨_, _, _, Option.bind_eq_some_iff.2 ⟨b, Option.filter_eq_some_iff.2 ⟨mb, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 al, Bool.and_eq_true_iff.2 ⟨lq, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 o.key, rt⟩⟩⟩⟩,
      Option.map_eq_some_iff.2 ⟨s, Option.filter_eq_some_iff.2 ⟨r, Bool.and_eq_true_iff.2 ⟨by simp [Card.ok, d, sd], lim_ok o⟩⟩, rfl⟩⟩, fit_of (by decide) (tl rfl) ?a, ?a⟩; rintro _ ⟨⟩; exact f
  · suffices ∃ s, l.mapM (fun l : Lq => (l.run S.net S.o S.T S.c x.s.toNat b x.c (x.c.tag S.o S.b0.d (sd S x.s)) (toInt q.hd.vbal) t.1.2.2 (q.acts true != [])).map (·, l.mm)) = some s ∧ ∀ y ∈ s.map fun s => (s.1.1, s.2), Fit y.1 from let ⟨s, r, f⟩ := this
      ⟨_, _, _, Option.bind_eq_some_iff.2 ⟨b, Option.filter_eq_some_iff.2 ⟨mb, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 al, Bool.and_eq_true_iff.2 ⟨lq, Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 o.key, rt⟩⟩⟩⟩,
        Option.bind_eq_some_iff.2 ⟨(), gd.2 (beq_self_eq_true _), Option.bind_eq_some_iff.2 ⟨t, p, Option.bind_eq_some_iff.2 ⟨s, r, rfl⟩⟩⟩⟩, fit_of (by decide) (fun u m => let ⟨_, a, c⟩ := mem_flatMap.1 m; tl (Option.mem_toList.1 a) u c) f, f⟩
    cases l; exact ⟨_, rfl, nofun⟩; obtain ⟨s, r, f⟩ := rn rfl t.1.2.2 (q.acts true != []); exact ⟨some (s, _), by rw [Option.mapM_some, r]; rfl, by rintro _ ⟨⟩; exact f⟩
omit O o d
theorem chg_in {o : Ops W4} {P : Par} {V Au low live au vr x r os p ys t rr bs} (hP : P.Ok) (ow : P.own = false) (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P)
    (b : DefaultFormat.build o P Au V low live au vr x r os = some (p, ys) ∨ DefaultFormat.buildW o P Au V low live au vr x r os t rr bs = some (p, ys)) : r.chg ∈ (p.q.acts false).map (·.v) := by
  rcases b with b | b
  · obtain ⟨r', ak, b⟩ := Option.bind_eq_some_iff.1 b; obtain ⟨_, kk, _, rfl⟩ := DefaultFormat.ask_spec hP.on ak
    simp only [Vs.build, Vs.req, PS.req, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at b
    obtain ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, p, b1, m, _, _, _, rfl, _⟩ := b
    obtain ⟨-, ps, pm⟩ := build_outs (nk := fun j => (pakV o au vr j).nk) hP ow b1 fun y m => ⟨hi y m, rfl, rfl⟩
    exact mem_map.2 ⟨_, pm.symm.subset (.head _), UInt64.ofNat_toNat⟩
  · obtain ⟨r', ck, _, q, p1, m, _, _, _, ak, a, b1, B1, _, rfl, -⟩ := wide_inv (rg := False) hP b hi nofun; obtain ⟨_, kk, _, rfl⟩ := DefaultFormat.ask_spec hP.on ak
    erw [(B1.wide (rr := rr) (bs := bs)).ok.acts hP, ← B1.ok.acts hP]; clear B1
    simp only [Vs.req, PS.req, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at a; obtain ⟨_, ⟨_, _, rfl⟩, rfl, rfl, _, rfl⟩ := a
    obtain ⟨-, ps, pm⟩ := build_outs (nk := fun j => (pakV o au vr j).nk) hP ow b1 fun y m => ⟨hi y m, rfl, rfl⟩
    exact mem_map.2 ⟨_, pm.symm.subset (.head _), UInt64.ofNat_toNat⟩
theorem dup1 (l : List Nat) (h : ∀ i ∈ l, i = 0) : l.eraseDups.length ≤ 1 := by
  have n := nodup_eraseDups l
  have m : ∀ i ∈ l.eraseDups, i = 0 := fun i u => h _ (mem_eraseDups.1 u)
  generalize l.eraseDups = r at *; rcases r with _ | ⟨_, _ | _⟩ <;> simp_all
theorem press_head {occ w br k en ys q l g r} (h : dv S occ w (br, .press k en ys q l) = some (g, r)) : g.head = names S.o q.hd.coin (q.acts true) ∧ ∀ t ∈ SingleDevice.pool S.net S.o S.T S.c occ w.toNat k en ys q l, g.pages = t.2 := by
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, z, c, t, d, rfl, -⟩ := h
  exact ⟨rfl, fun _ e => by cases c.symm.trans e; rfl⟩
theorem lane_read {occ w br k en l g r} (h : dv S occ w (br, .lane k en l) = some (g, r)) (f : ∀ y ∈ g.lane, Fit y.1) (i : (l.x.ins.map (·.id)).headD 0 ≠ 0) : (read S (g, [])).isSome := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; replace h := Option.map_eq_some_iff.1 h; obtain ⟨s, u, e⟩ := h; cases e; obtain ⟨-, f1, f2, -⟩ := run_ln (Option.filter_eq_some_iff.1 u).1
  exact Option.isSome_iff_exists.2 ⟨_, ite_eq_left (by simp [names, inA, Sec.head] at i f1 f2 ⊢; exact ⟨i, ⟨by omega, f2⟩, fun _ _ m => ((f _ rfl).2.1 _ m).2⟩)⟩
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
attribute [local irreducible] FixedLane.prim TransparentLane.laneMsg Codec.toLE
variable (cf : Conf) (X : Xt)
/-- dials and rows agree; hash signers, no cc -/
structure LiveOk : Prop where
  (ok : OkSetup (setup cf X)) (la : DevicePress.Lawful cf.d.o cf.tb) (tx : ∀ V ∈ DefaultFormat.all cf.tb.tab, 0 < V.s.t) (cc : cf.d.ccs = []) (eo : cf.d.eo = false)
  row : ∀ l, FixedLane.br (l + 1) = (cf.at l).P.branch.toNat ∧ ∃ B ∈ cf.tb.at? (cf.at l).P.branch, B.par = (cf.at l).P ∧ B.d = X.b0.d ∧ B.alg = X.b0.alg ∧ (B.cc || B.au == .e) = false ∧ if cf.d.sp = 0 then B.tmax ≤ B.r else cf.d.sp = B.r
def cdOf (x : Ac) : Cd := ⟨x.c, x.c.tag cf.d.o X.b0.d (sd (setup cf X) x.s), akOf (setup cf X) x⟩
def meanD (a : AK) (p : Pl) : List (Safe.Call W) := p.plan.toList.flatMap fun y => (DefaultFormat.all cf.tb.tab).flatMap fun V => (getYV cf.d.o p.ev V).toList.flatMap fun ys =>
  (y.q.acts false).flatMap fun n => DevicePress.meanC cf.d.o (cf.at (p.y - 1)).P V ys a.au a.vr n.v y.q
variable {cf X}
theorem build_more {cc o k l x i pl co p a} (h : buildPlan cf cc o k l x i pl co = some p) (ka : k[x.acct]? = some a) (c : cf.d.ccs = []) : (p.plan = none → ∀ s ∈ p.sec, cf.m * unL s ≤ secFee s ∧ secFee s ≤ 4 * (cf.m * unL s)) ∧
    ∀ y ∈ p.plan, ∃ b z ys, ask cf a l x i pl co = some b ∧ y = z.withMemo (z.q.hd.memo ++ []) ∧ p.sec = b.sec ∧ p.ev = ys.flatMap (b.V.s.putY cf.d.o) ∧ b.shows cf a l x y.q.hd ys = true ∧ let d := cf.at l
      (if d.sp != 0 && d.sp < a.t then DefaultFormat.buildW d.o d.P cf.au b.V low (fun _ => true) a.au a.vr b.e b.r b.os a.t d.sp (tight d.sp (sfn (b.quo.getD []))) else DefaultFormat.build d.o d.P cf.au b.V low (fun _ => true) a.au a.vr b.e b.r b.os) = some (z, ys) := by
  have z (b) : (cf.at l).cc b = false := congrArg (·.contains b) c
  simp only [buildPlan, ka, z, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_some] at h; obtain ⟨_, -, h⟩ := h; split at h
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, e, rfl⟩ := h; have e := gd e; refine ⟨fun _ s m => ?_, nofun⟩; cases m
    simp only [Bool.and_eq_true, decide_eq_true_eq, WalletRules.feeOk] at e; obtain ⟨⟨⟨⟨⟨⟨e, -⟩, -⟩, -⟩, -⟩, f⟩, -⟩ := e; generalize ite (x.fee = 0) _ _ = j at f ⊢; generalize coinsOf i = es at e f ⊢
    have u z : unL z = (secF z 0 0).u := rfl
    have v (y e c) : secFee (draftL cf a x es y e c co) = Lane.vE es - (Lane.vO x.outs + c) := by obtain ⟨a1, -, r, a2, a3, -⟩ := draft_outs (cf := cf) a x es y e c co; rw [secFee, a1, a2, ← a3]; simp [Lane.vO]
    rw [u, v]; generalize WalletRules.Form.u _ = n at f ⊢; split at f <;> rename_i g <;> simp only [g, ite_true, ite_false] <;> omega
  · simp only [Option.bind_eq_some_iff] at h; obtain ⟨b, hb, h⟩ := h
    split at h <;> rename_i q <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h <;> obtain ⟨⟨y, ys⟩, e, _, w, rfl⟩ := h <;> refine ⟨nofun, fun _ m => ?_⟩ <;> cases m
    exact ⟨b, y, ys, hb, rfl, rfl, rfl, gd w, (ite_eq_left q).trans e⟩; exact ⟨b, y, ys, hb, rfl, rfl, rfl, gd w, (ite_eq_right q).trans e⟩
theorem ask_V {a l x i pl co b} (h : ask cf a l x i pl co = some b) (on : ∀ k, (cf.at l).P.off k = false) (n : DefaultFormat.row cf.tb.tab (cf.at l).P.branch ≠ []) :
    (∃ f, (b.V, f) ∈ DefaultFormat.row cf.tb.tab (cf.at l).P.branch) ∧ ∀ y ∈ b.r.to, b.V.s.t ≤ y.2.2.length := by
  simp only [ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨tt, e, _, -, rfl⟩ := h; refine ⟨?_, forall_mem_map.2 fun _ _ => by simp; omega⟩
  cases tt; · simp only [prefV]; revert n; cases DefaultFormat.row .. <;> simp; exact (Bool.eq_false_or_eq_true _).symm.imp (fun e => .inl (by rw [← e])) fun e => .inl (by rw [← e])
  obtain ⟨_, -, u⟩ := Safe.mapM_back e _ (.head _); obtain ⟨_, v, rfl⟩ := Option.map_eq_some_iff.1 u; exact (DefaultFormat.getPub_spec on v).1
/-- The device answers, and the pages read -/
theorem built_answers (L : LiveOk cf X) {D} (nc : Safe.NC cf.d.o.H (zero cf.d.o) D) (num : Safe.NumInj cf.d.o) {c bn cc o k ch a i pl co p} (h : build (cf.for c bn) cc o k ch a i pl co = some p) {x : Ac} (w : x.Ok (setup cf X))
    (md : SingleDevice.algOf x.c = X.b0.alg ∧ x.c.n < 256 ∧ ∀ B ∈ cf.tb.rows, x.c.t.toNat ≤ B.tmax) (ka : k[a.acct]? = some (akOf (setup cf X) x)) (sb : meanD cf (akOf (setup cf X) x) p ⊆ D)
    (zk : ∀ z ∈ p.sec, x.zk ≠ [] ∧ 0 ∉ z.ins.map (·.id)) (c' o' rd co') :
    ∃ g r, dPress (cf.for c' 0) (sdK cf X x.s) (req o' k p rd (cdOf cf X x)) co' = some (g, r) ∧ (OnceLinks.read (setup cf X) g).isSome := by
  obtain ⟨h0, pm, -⟩ := build_sane h; obtain ⟨fm, sy, -⟩ := build_firm h; obtain ⟨rfl, ey, ne, -, _, ka', kd⟩ := build_act h0; cases ka.symm.trans ka'; obtain ⟨fee, po⟩ := build_more h0 ka L.cc
  obtain ⟨bl, B, mb, eP, ed, ea, ce, sp⟩ := L.row ch.length; replace mb := Option.mem_def.1 mb; have z0 : zero cf.d.o = .z := congrFun L.ok.num.1 0
  simp only [Pl.says, ka, Option.any_some, Bool.and_eq_true, isPerm_iff, decide_eq_true_eq, Option.all_eq_true] at sy; obtain ⟨⟨⟨⟨⟨⟨s0, s1⟩, s2⟩, -⟩, -⟩, -⟩, -⟩ := sy
  simp only [Pl.firm, Bool.and_eq_true, Option.all_eq_true, bne_iff_ne] at fm; obtain ⟨⟨f1, f2⟩, -⟩ := fm
  have bz : UInt64.ofNat (FixedLane.cz.branch p.y) = (cf.at ch.length).P.branch := by rw [ey]; exact (congrArg _ bl).trans UInt64.ofNat_toNat
  have lq (v : Int) (vl : ∀ z ∈ p.sec, z.memo = 0 ∧ Lane.vO z.outs ≤ z.vin + v ∧ v.natAbs < 2 ^ 64 ∧ (v ≤ 0 ∨ z.vin = 0)) : ∀ l ∈ p.sec.map fun z => (⟨p.y, z, [], ltx x.c.t.toNat x.zk, secLeaves z, (enc co').toList.take 16⟩ : SingleDevice.Lq),
      LqOk (setup cf X) x v l ∧ (setup cf X).c.branch l.y = (cf.at ch.length).P.branch.toNat := fun l m => by
    obtain ⟨z, u, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨k1, -⟩ := zk z u; have j : ∀ i ∈ z.ins.map fun _ => 0, i = 0 := forall_mem_map.2 fun _ _ => rfl
    refine ⟨⟨k1, rfl, rfl, (vl z u).1, len16 _, fun i m => j i (mem_eraseDups.1 m), dup1 _ j, (f1 z u).1.1.1, (f1 z u).1.1.2, (vl z u).2, ?_⟩, ey ▸ bl⟩
    have := s1 z u; have s2 := s2.length_eq; rw [u, Option.toList_some, flatMap_singleton, length_drop, show (akOf _ x).zk.isEmpty = false from isEmpty_eq_false_iff.2 k1] at s2; exact s2 ▸ this
  have fin {A g ps ls} (e : (req o' k p rd (cdOf cf X x)).ask (cf.for c' 0) co' = some ((cf.at ch.length).P.branch, A)) (d : dv (setup cf X) (occ (cf.for c' 0) (sdK cf X x.s) (req o' k p rd (cdOf cf X x)).x) x.s (_, A) = some (g, .sigs ps ls)) (f : g.fit = true) :
      ∃ r, dPress (cf.for c' 0) (sdK cf X x.s) (req o' k p rd (cdOf cf X x)) co' = some ((g, []), r) := ⟨_, Option.bind_eq_some_iff.2 ⟨(g, .sigs ps ls), Option.bind_eq_some_iff.2 ⟨_, e,
        Option.filter_eq_some_iff.2 ⟨d, f⟩⟩, rfl⟩⟩
  rcases kd with ⟨-, pp, f, -, -, le, es⟩ | ⟨-, _, _, _, -, -, -, -, -, -, _, -, pp, -⟩
  · obtain ⟨a1, -, r, a2, a3, -⟩ := draft_outs (cf := cf.for c bn) (akOf (setup cf X) x) p.act p.ents (ch.length + 1) (ch.length + 41) (Lane.vE p.ents - Lane.vO p.act.outs - f) co
    have m0 : (draftL (cf.for c bn) (akOf (setup cf X) x) p.act p.ents (ch.length + 1) (ch.length + 41) (Lane.vE p.ents - Lane.vO p.act.outs - f) co).memo = 0 := rfl
    generalize draftL .. = z at *; replace lq := lq 0 fun _ u => by cases es.symm.trans u; exact ⟨m0, by rw [a1, a2]; simp only [Lane.vO, map_append, sum_append] at *; omega, by decide, .inl (Int.le_refl _)⟩
    rw [es] at lq; obtain ⟨g, _, _, d, ft, fl⟩ := dev_live L.ok w ed (A := .lane _ _ _) mb (md.1.trans ea.symm) 0 lq _ rfl (.inl ⟨_, rfl, rfl⟩)
    obtain ⟨r, e⟩ := fin (by simp only [Rq.ask, req, pp, es, bz, Option.map_none, Option.map_some, Option.filter_some]; exact congrArg _ (ite_eq_left (Bool.and_eq_true_iff.2 ((fee pp z es).imp decide_eq_true decide_eq_true)))) d ft
    refine ⟨_, r, e, lane_read d fl ?_⟩; have := (zk z es).2; rw [pp, es] at f2; replace f2 : (!z.ins.isEmpty) = true := f2; revert f2 this; dsimp only; cases z.ins; nofun; exact fun n _ e => n (mem_cons.2 (.inl e.symm))
  generalize Plan.withMemo .. = y at pp; obtain ⟨b, z, ys, ak, rfl, es, ev, sh, bd⟩ := po y pp; obtain ⟨-, -, a3, a4, -, a6, -, a8⟩ := ask_spec ak; obtain ⟨-, rw'⟩ := DevicePress.row_at mb; have hP := eP ▸ (L.ok.par B (at_mem mb))
  have bo := L.la.ok; simp only [Table.ok, Bool.and_eq_true, all_eq_true] at bo; replace bo := bo.1.1 B (at_mem mb); simp only [Branch.ok, Bool.and_eq_true, all_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff] at bo
  obtain ⟨⟨f, my⟩, tl⟩ := ask_V ak hP.1.on (rw' ▸ bo.1.2); have mV := DefaultFormat.row_all my; replace my : (b.V, f) ∈ B.memo := rw' ▸ my; obtain rfl : f = true := (bo.2.2 _ my).1.1.1
  have u : ∀ Z ∈ B.memo, Z.1.s.par cf.d.o = b.V.s.par cf.d.o → Z = (b.V, true) := fun Z m e => Prod.ext (L.la.one _ (DefaultFormat.row_all (rw' ▸ m)) _ mV e) (bo.2.2 _ m).1.1.1
  simp only [Bq.shows, Bool.and_eq_true, beq_iff_eq, all_eq_true, bne_iff_ne, Option.all_eq_true, ← es, ← ey, show ys.flatMap (b.V.s.putY ((cf.for c bn).at ch.length).o) = _ from ev.symm] at sh
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, ⟨⟨-, h6⟩, -⟩, h7⟩, ⟨h8, h9⟩, -⟩, -, h10⟩ := sh; generalize eq : (z.withMemo (z.q.hd.memo ++ [])).q = q at *
  replace lq := lq (toInt q.hd.vbal) fun s m => by
    obtain ⟨_, _, _, rfl⟩ := a6 s (es ▸ m); obtain ⟨⟨-, i⟩, j⟩ := h10 _ m; refine ⟨rfl, by omega, by have := q.hd.vbal.toNat_lt; unfold toInt; split <;> omega, ?_⟩
    refine (Bool.or_eq_true_iff.1 i).imp (fun e => ?_) beq_iff_eq.1; rw [h5, a3, Act.coins, e]; simp
  generalize el : p.sec.map (fun z => (⟨p.y, z, [], ltx x.c.t.toNat x.zk, secLeaves z, (enc co').toList.take 16⟩ : SingleDevice.Lq)) = l at lq
  have su : (TransparentLane.reads (setup cf X).c).surplus cf.d.o (cf.at ch.length).P q.hd (l.map fun l => (l.y, false, l.x)) = some 0 := by rw [← el]; revert h6; cases p.sec <;> exact id
  have ⟨t, pr, cs, _⟩ : ∃ t, SingleDevice.pool FixedLane.prim cf.d.o cf.tb (setup cf X).c (occ (cf.for c' 0) (sdK cf X x.s) (req o' k p rd (cdOf cf X x)).x) x.s.toNat x.c (cdOf cf X x).en ys q l = some t ∧
      consents ⟨x.c.avk cf.d.o B.d (sd (setup cf X) x.s), 0, 0, q.hd.As.length, b.r.to.map fun y => (b.V.s.fp cf.d.o y.1, y.2), laneKeys (if x.c.single && SingleDevice.own l then some x.c.label.toNat else none) (SingleDevice.own l), some (x.c.avk cf.d.o B.d (sd (setup cf X) x.s)), [],
        b.r.cap.toNat, b.r.pub, 0, 0, 2 ^ 64, b.r.lane, none⟩ t.2 = true ∧ t.1.2.1 = if b.r.ins = [] then [] else [(x.c.key, q.msg cf.d.o (cf.at ch.length).P)] := by
    have c8 : cf.tb.cap = 8 := L.ok.tab.2.2.2.2; have tm := md.2.2 B (at_mem mb); have lw : ([] : List W).length = B.cc.toNat * z.q.hd.As.length := by rw [(Bool.or_eq_false_iff.1 ce).1]; simp
    have lm : (if x.c.single && SingleDevice.own l then some x.c.label.toNat else none).all (· < cf.tb.cap) = true := by
      split; swap; rfl; rename_i e; obtain ⟨-, -, -, i, u, v⟩ := w.one (Bool.and_eq_true_iff.1 e).1; replace u : i < cf.tb.cap := u; rw [v, L.ok.num.1, show numW i = .ofNat i from congrArg W4.ofNat (by omega), W4.toNat_ofNat (by omega)]; simpa using u
    have t7 : b.r.ext.till ≠ 0 ∨ (cf.at ch.length).P.win ≠ 0 := by split at h7; exact .inr (bne_iff_ne.1 (Bool.and_eq_true_iff.1 h7).1); exact .inl ‹_›
    have fw : b.os.countP (· != 0) ≤ 2 := by rw [a8, countP_map]; exact Nat.le_trans (countP_mono_left fun n _ e => by cases n; cases e; rfl) s0
    have dz : ∀ v ∈ l.map fun l => (l.y, false, l.x), (TransparentLane.reads (setup cf X).c).dig v ≠ zero cf.d.o := fun v m => by rw [← el, Option.map_map] at m; obtain ⟨s, m', rfl⟩ := Option.map_eq_some_iff.1 m; rw [z0]; exact (f1 s m').1.2
    have mc (m : b.r.chg ∈ (z.q.acts false).map (·.v)) : DevicePress.meanC cf.d.o (cf.at ch.length).P b.V ys (x.c.avk cf.d.o B.d (sd (setup cf X) x.s)) (x.vr (setup cf X)) b.r.chg q ⊆ D := fun _ j => by
      obtain ⟨n, m, e⟩ := mem_map.1 m; refine sb (mem_flatMap.2 ⟨_, Option.mem_toList.2 pp, mem_flatMap.2 ⟨_, mV, mem_flatMap.2 ⟨ys, Option.mem_toList.2 h2, mem_flatMap.2 ⟨n, m, ?_⟩⟩⟩⟩); rw [e, eq, ey]; rw [ed] at j; exact j
    have lt := (bX1 (cf.at ch.length).P b.e b.r.ext.till).toNat_lt; replace h8 : ∀ y ∈ b.r.ins, y.2.pk = (pakV cf.d.o (x.c.avk cf.d.o B.d (sd (setup cf X) x.s)) (x.vr (setup cf X)) y.1.2).pk cf.d.o (cf.at ch.length).P := ed ▸ h8
    rw [cdOf, ← ed, ← eq]; rw [← eq] at mc su; dsimp only [akOf, Ac.key] at bd; rw [show (setup cf X).b0.d = _ from ed.symm, show ((cf.for c bn).at ch.length).sp = cf.d.sp from rfl] at bd; by_cases wd : cf.d.sp ≠ 0 ∧ cf.d.sp < x.c.t.toNat
    · replace bd := (ite_eq_left (Bool.and_eq_true_iff.2 (wd.imp bne_iff_ne.2 decide_eq_true))).symm.trans bd; rw [ite_eq_right wd.1] at sp; rw [sp] at bd
      exact DevicePress.wide_release nc hP.1 hP.2.2.2 num (L.la.of mV) mb eP my u bd h8 (fun y m => .inl (h9 y m)) lw ⟨lim_ok w, lm⟩ tm ⟨by omega, by omega⟩ t7 fw (mc (chg_in hP.1 hP.2.2.2 h8 (.inr bd))) (by rw [ce]; nofun) ⟨su, by decide, Int.le_refl _⟩ dz
        (fun _ => by simp) rfl (.refl _) rfl (.inl rfl) ⟨rfl, rfl, Int.le_refl _⟩ (Int.le_refl _) (Int.le_refl _) rfl rfl (.inr (by dsimp only; omega))
    · replace bd := (ite_eq_right fun e => wd ((Bool.and_eq_true_iff.1 e).imp bne_iff_ne.1 of_decide_eq_true)).symm.trans bd
      exact DevicePress.build_release nc hP.1 hP.2.2.2 num (L.la.of mV) mb eP my u bd h8 (fun y m => .inl (h9 y m)) lw ⟨lim_ok w, lm⟩ ⟨by split at sp <;> omega, tm⟩ ⟨by omega, by omega⟩ t7 fw (mc (chg_in (t := 0) (rr := 0) (bs := fun _ => 0) hP.1 hP.2.2.2 h8 (.inl bd))) (by rw [ce]; nofun)
        ⟨su, by decide, Int.le_refl _⟩ dz (fun _ => by simp) rfl (.refl _) rfl (.inl rfl) ⟨rfl, rfl, Int.le_refl _⟩ (Int.le_refl _) (Int.le_refl _) rfl rfl (.inr (by dsimp only; omega))
  obtain ⟨g, _, _, d, ft, fl⟩ := dev_live L.ok w ed (A := .press _ _ ys q l) mb (md.1.trans ea.symm) _ lq _ rfl (.inr ⟨_, _, _, t, rfl, rfl, h3.symm, pr⟩)
  obtain ⟨r, e⟩ := fin (by
    simp only [Rq.ask, req, pp, bz, Option.map_some, eq, show (cf.for c' 0).d.eo = false from L.eo, Bool.not_false, Bool.true_or, Bool.and_true, show DefaultFormat.row (cf.for c' 0).tb.tab _ = _ from rw']
    cases f : B.memo.find? _; exact (find?_eq_none.1 f _ my (beq_iff_eq.2 h1)).elim
    have := find?_some f; cases u _ (mem_of_find?_eq_some f) (Option.some.inj ((beq_iff_eq.1 this).symm.trans h1)); rw [Option.bind_some, show getYV (cf.for c' 0).d.o p.ev b.V = _ from h2, ← el]; rfl) d ft
  obtain ⟨_, G, _, _, _, s, _, _, _, og, k0, -, ⟨_, m', rfl⟩, pg, su', n0, lo⟩ := press_shape d; cases mb.symm.trans (h3 ▸ m'); rw [eP] at su'; cases su.symm.trans su'; obtain ⟨hd, e2⟩ := press_head d
  refine ⟨_, r, e, Option.isSome_iff_exists.2 ⟨_, read_press og k0 pg (fun y m => ⟨lo y m, fun f u => ((fl y m).2.1 f u).2⟩) (fun n => ?_) (fun y m => ?_) ?_⟩⟩
  · cases n0 n; have i := (Option.ite_none_right_eq_some.1 su).1; simp only [Bool.and_eq_true, beq_iff_eq] at i; exact ⟨i.1.1.trans z0, by rw [i.2]; rfl⟩
  · have := isPerm_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 cs).1).2; rw [← e2 t pr, pg, banner, trips, (og.read (by simp [infos])).2.1] at this; swap; nofun
    obtain ⟨v, n, rfl⟩ := mem_map.1 (this.subset m); exact ne_nil_of_length_pos (Nat.lt_of_lt_of_le (L.tx _ mV) (tl v n))
  · rw [hd]; intro n; simp only [names, inA, map_eq_nil_iff, append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not] at n
    refine ne (map_eq_nil_iff.1 (Perm.eq_nil (pm.symm.trans (.of_eq ?_)))); simp only [Pl.ins, pp, Option.toList_some, flatMap_singleton, eq, n.2, map_nil, nil_append]
    cases e : p.sec; rfl; rename_i s; rw [e] at h6; have i := (Option.ite_none_right_eq_some.1 h6).1; have := (zk s e).2; simp only [Bool.and_eq_true, beq_iff_eq, n.1, TransparentLane.reads] at i; replace i := i.1.2; rw [Option.toList_some, flatMap_singleton]; revert i this; cases s.ins <;> simp +contextual
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.built_answers
#print axioms LedgerRules.HushGames.OnceLinks.chg_in
#print axioms LedgerRules.HushGames.OnceLinks.dev_live
