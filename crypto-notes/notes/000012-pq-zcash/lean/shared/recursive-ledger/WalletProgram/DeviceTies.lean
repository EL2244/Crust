import WalletProgram.Devices
import WalletProgram.DeviceAsks
/-! Ties of the device: the device is SingleDevice.give; cards, keys, answers. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits List
variable {cf : Conf} {s : Sd}
attribute [local irreducible] FixedLane.prim FixedLane.cz TransparentLane.laneMsg Codec.toLE
abbrev rel (cf : Conf) (s : Sd) (x : List W) := SingleDevice.give FixedLane.prim cf.d.o cf.tb (fun _ => s.kl) FixedLane.cz (occ cf s x) s.sn
/-- an answer that the user lets out is SingleDevice.give on her act (release_sigs, join_end, lane_end, again_once apply) -/
theorem press_release {x co g sg a} (h : dPress cf s x co = some (g, sg)) (u : means cf a g = true) :
    ∃ act ∈ a.one cf g.1, ∃ k ∈ x.ask cf co, ∃ ps ls, rel cf s x.x (who cf a.acct a.src) act k.1 k.2 = some (.sigs ps ls) ∧ sg = sgOf cf s x co ps ls := by
  obtain ⟨_, e, y⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 u).2; obtain ⟨act, e, v⟩ := Option.bind_eq_some_iff.1 e
  simp only [dPress, Option.bind_eq_some_iff] at h; obtain ⟨⟨z, r⟩, ⟨k, a, b⟩, c⟩ := h
  cases r <;> cases c; obtain ⟨b, f⟩ := Option.filter_eq_some_iff.1 b
  exact ⟨act, e, k, a, _, _, by simp only [rel, SingleDevice.give, SingleDevice.release, b, Option.bind_some, v]; rw [Option.filter_some, ite_eq_left (by rw [y, f]; rfl)]; rfl, rfl⟩
/-- what the act is read as: all from the user's words, but vin (coins only), the branch and one bit -/
theorem one_spec {a : Act} {g act} (h : a.one cf g = some act) : let src := a.src; ∃ L : SingleDevice.LMeans, ∃ w, (a.was ≠ .z → w = some a.was) ∧ L.named = a.outs.drop a.self ∧ L.exp = a.late + 1 ∧ L.memo = [] ∧
    (a.kind = .lane ∧ a.to = [] ∧ L.tip = a.cap ∧ (a.amt ≠ 0 → L.vin = a.amt) ∧ act = .move src L w ∨ a.kind ≠ .lane ∧ L.tip = 0 ∧ (a.kind ≠ .deposit → L.vin = 0) ∧ ∃ M P, act = .pay M (if a.kind = .deposit ∨ a.outs ≠ [] then L else none) w ∧
      M.src = src ∧ M.cap = a.cap ∧ M.tip = 0 ∧ M.till = (if a.last = 0 then (a.late : Int) else 0) ∧ M.total = (if a.kind = .deposit ∨ a.amt = 0 then none else some (a.amt : Int)) ∧ M.last = a.last - 1 ∧ M.rest = 0 ∧ M.parts = [] ∧ M.out = (if a.kind = .deposit then -(a.amt : Int) else Lane.vO a.outs) ∧
      (M.seat = 0 ∧ ∃ b, P = parOf cf b) ∧ (a.kind ≠ .deposit → M.keys = [] ∧ M.into = none) ∧ (∀ v ∈ M.into, v = src) ∧
      a.to.mapM (fun y => (DefaultFormat.getPub cf.d.o P cf.tb.tab y.1).map fun (V, x) => (V.s.fp cf.d.o x, (.ofNat y.2.1 : U), y.2.2 ++ .replicate (V.s.t - y.2.2.length) .z)) = some M.pay ∧ ∀ y ∈ a.to, y.2.1 < 2 ^ 63) := by
  unfold Act.one at h; dsimp only at h ⊢; split at h <;> rename_i k
  · obtain ⟨e, h⟩ := Option.ite_none_right_eq_some.1 h; cases h
    exact ⟨_, _, fun z => ite_eq_right z, rfl, rfl, rfl, .inl ⟨by simpa using k, by simp_all, by simp, by simp +contextual [k], rfl⟩⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨br, -, pay, p, _, u, rfl⟩ := h
    refine ⟨_, _, fun z => ite_eq_right z, ?_, ?_, ?_, .inr ⟨by simpa using k, ?_, ?_, _, _, congrArg (SingleDevice.Act.pay _ · _) (ite_congr (by simp) (fun _ => rfl) fun _ => rfl), rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ⟨rfl, _, rfl⟩, ?_, ?_, p, ?_⟩⟩ <;>
      simp_all [guard, Option.mem_def]
    exact u
theorem fit_spec {y x} (h : fit cf y x = true) : keysR cf y = [x.k] ∧ cdAcct x = 0 ∧ ∃ k ∈ y.ks[place x]?, x.c = y.card cf (place x) k.1 ∧ y.ks.length = cf.n ∧ cf.t < 2 ^ 64 := by
  obtain ⟨k, a, b⟩ := (Option.any_eq_true _ _).1 h; obtain ⟨b, c, e⟩ := of_decide_eq_true b
  exact ⟨by rw [c]; rfl, by rw [cdAcct, b]; rfl, k, a, b, e⟩
/-- the keys of a roster: avk of its quorum, its view root -/
theorem ak_spec (y : Ro) : (y.ak cf).au = ((y.r cf).quo cf.d.o).au cf.d.o cf.dq ∧ (y.ak cf).vr = (y.r cf).vr cf.d.o := ⟨rfl, rfl⟩
theorem dev_inv {br a x y} (h : dev cf s br a x = some y) : SingleDevice.device FixedLane.prim cf.d.o cf.tb (fun _ => s.kl) FixedLane.cz (occ cf s x) s.sn br a = some y := (Option.filter_eq_some_iff.1 h).1
theorem at_mem {br b} (h : cf.tb.at? br = some b) : b ∈ cf.tb.rows := mem_of_find?_eq_some (Option.filter_eq_some_iff.1 h).1
theorem mkCd_inv (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) {ks zk y g x} (h : mkCd cf s ks zk y = some (g, x)) : y.2 = .card (x.c, x.en) ∧ x.k = ⟨x.c.avk cf.d.o cf.dq s.w, x.c.view cf.d.o s.w, x.c.t.toNat,
    ks ++ (if x.c.single then [(x.c.key, (s.kl (x.c.seed cf.d.o s.w)).2)] else []), zk ++ if x.c.single then (TransparentLane.single FixedLane.prim s.sn x.c.label).keys.map fun k => (W4.ofNat k).toNat else []⟩ := by
  obtain ⟨z, r⟩ := y; cases r <;> try cases h
  rw [mkCd] at h; split at h <;> cases h; rename_i e
  obtain ⟨b, m, e⟩ := Option.bind_eq_some_iff.1 (dev_inv e); replace m := (Option.filter_eq_some_iff.1 m).1; obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e; cases e
  refine ⟨rfl, ?_⟩; rw [dq b (at_mem m)]; dsimp only; split <;> simp
/-- an honest member's card is the roster's card at its place, with her leaf, and its keys are the roster's -/
theorem enrol_card (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) {y g x} (h : dEnrol cf s y = some (g, x)) : let l := myLeaf cf.d.o s.kl s.w cf.label
    y.ks[x.c.place]? = some l ∧ x.c = y.card cf x.c.place l.1 ∧ x.k = y.ak cf := by
  obtain ⟨z, e, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨c, k⟩ := mkCd_inv dq h
  obtain ⟨b, m, e⟩ := Option.bind_eq_some_iff.1 (dev_inv e); replace m := (Option.filter_eq_some_iff.1 m).1; obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.1 e; cases c
  obtain ⟨_, m', e⟩ := Option.bind_eq_some_iff.1 e1; cases m.symm.trans m'; obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e; obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e; obtain ⟨u, e⟩ := Option.ite_none_right_eq_some.1 e
  have e := (Prod.mk.inj (Option.some.inj e)).1.symm; rw [dq b (at_mem m)] at e
  simp only [Roster.cks, all_cons, b.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at u
  have l : y.ks.idxOf (myLeaf cf.d.o s.kl s.w cf.label) < y.ks.length := (show y.cs.length = _ from u.1.2) ▸ (List.getElem?_eq_some_iff.1 u.2.2.1).1
  refine ⟨by rw [e]; exact List.getElem?_eq_some_iff.2 ⟨l, getElem_idxOf l⟩, by rw [e]; rfl, ?_⟩
  rw [k, e]; simp [Ro.ak, Roster.card, Ro.card, Card.avk, Card.view, Ro.r]
theorem enrol_fits (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) (t : cf.t < 2 ^ 64) {y g x} (n : y.ks.length = cf.n) (h : dEnrol cf s y = some (g, x)) : fit cf y x = true :=
  let ⟨a, b, c⟩ := enrol_card dq h; (Option.any_eq_true _ _).2 ⟨_, a, decide_eq_true ⟨b, c, n, t⟩⟩
theorem keys1_spec {l ks} (h : keys1 cf l = some ks) : ks.length = cf.tb.cap ∧ ∀ i < cf.tb.cap, ∃ x ∈ l, x.c.single = true ∧ x.c.label = cf.d.o.num i ∧ ks[i]? = some x.k := by
  have g : ∀ {α β : Type} {f : α → Option β} {l : List α} {r : List β}, l.mapM f = some r → l.map f = r.map some := fun {_ _ f l} => by
    induction l with
    | nil => intro r h; cases h; rfl
    | cons a _ i => intro r h; simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, u, _, v, rfl⟩ := h; simp [u, i v]
  have e := g (Option.filter_eq_some_iff.1 h).1; refine ⟨by simpa using (congrArg length e).symm, fun i u => ?_⟩
  have := congrArg (·[i]?) e; simp only [getElem?_map, getElem?_range u, Option.map_some] at this
  obtain ⟨k, a, b⟩ := Option.map_eq_some_iff.1 this.symm; obtain ⟨x, c, rfl⟩ := Option.map_eq_some_iff.1 b.symm
  have := find?_some c; have := Bool.and_eq_true_iff.1 this; exact ⟨x, mem_of_find?_eq_some c, this.1, beq_iff_eq.1 this.2, a⟩
/-- a kept answer: on this plan's txid, under the key at the card's place in the HOST's keys; one valid lane signature for each leaf in use -/
theorem good_sound {a ks p rd x g} (h : good cf a ks p rd x g = true) : ∃ k ∈ ks[p.act.acct]?, g.tx = txOf cf (p.plan.map (·.q)) p.sec ∧
    (∀ y ∈ p.plan, y.q.tau = none → let m := y.q.msg cf.d.o (parOf cf y.q.hd.branch); g.ss = [(k.au, m)] ∧ ∃ e ∈ k.ks[place x]?, ver cf a (rd.at p x) e.1 m g.g = true) ∧
    g.ls.length = (p.sec.toList.flatMap secLeaves).length ∧ ∀ e ∈ g.ls, e.1.1 = k.zk.getD (place x) 0 ∧ ∃ z ∈ p.sec, ∃ m ∈ TransparentLane.laneMsg FixedLane.cz p.y z g.tx ((p.plan.map (toInt ·.q.hd.vbal)).getD 0) e.1.2,
      FixedLane.prim.verify (Codec.toLE 32 e.1.1) (TransparentLane.lctx FixedLane.prim) (Codec.toLE 32 m) e.2.data.toList = true ∧ a.lok (.ofNat e.1.1, .ofNat m) = true := by
  obtain ⟨k, m, h⟩ := (Option.any_eq_true _ _).1 h
  simp only [Bool.and_eq_true, beq_iff_eq, all_eq_true, Option.any_eq_true, Option.bind_eq_some_iff] at h; obtain ⟨⟨⟨⟨⟨⟨-, t⟩, b⟩, -⟩, c⟩, d⟩, e⟩ := h
  refine ⟨k, m, t, fun y u v => ?_, by simpa using congrArg length d, fun z u => ?_⟩
  · rw [Option.mem_def.1 u] at b c; simp only [Option.map_some, Option.filter_some, v] at b c; exact ⟨b, c _ (.head _)⟩
  · obtain ⟨_, -, w⟩ := mem_map.1 (d ▸ mem_map_of_mem (f := Prod.fst) u); have w := (congrArg Prod.fst w).symm
    obtain ⟨n, ⟨q, i, j⟩, v⟩ := e z u; exact ⟨w, q, i, n, by rw [t]; simpa [Function.comp_def] using j, by rw [w]; exact v⟩
theorem mapM_map {α β : Type} {f : α → Option β} {l : List α} : ∀ {r : List β}, l.mapM f = some r → l.map f = r.map some := by
  induction l with
  | nil => intro r h; cases h; rfl
  | cons a _ i => intro r h; simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, u, _, v, rfl⟩ := h; simp [u, i v]
/-- the card is this device's, as mkCd gave it, and the host's keys are the card's -/
structure Own (cf : Conf) (s : Sd) (x : Cd) : Prop where
  au : x.k.au = x.c.avk cf.d.o cf.dq s.w
  vr : x.k.vr = x.c.view cf.d.o s.w
  t : x.k.t = x.c.t.toNat
  key : (x.k.ks[x.c.place]?).map (·.1) = some x.c.key ∧ x.c.key = (s.kl (x.c.seed cf.d.o s.w)).1
  one : x.c.single = true → ltx x.k.t x.k.zk = TransparentLane.single FixedLane.prim s.sn x.c.label ∧ x.c.place = 0
section
open TransparentLane
variable {net : Prim} {o : Ops W4} {c : Cf W4 Bytes}
theorem lane_sigs {d sn test k z y x v mo m cl ks rn r} (e : ks ≠ [] → mo = some m) (h : devLane net o d c sn test k z y x v mo cl ks rn = some r) : let pk := z.keys.getD k.place 0; let l := lab net k.label z.less
    r.2.map (·.1) = ks.map (fun i => (pk, lamOf net (view net o z (k.view o (acctSeed net sn))) i)) ∧
    ∀ e ∈ r.2, ∃ g, laneMsg c y x m v e.1.2 = some g ∧ e.2 = net.sign (sec net sn l 0) (sec net sn l 1) (Codec.toLE 32 pk) (lctx net) (Codec.toLE 32 g) rn := by
  simp only [devLane, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨-, -, lams, l1, gs, l2, rfl⟩ := h
  replace l1 := mapM_map l1; replace l2 := mapM_map l2
  have f : mo.toList.flatMap (fun m => lams.map (m, ·)) = lams.map (m, ·) := by
    cases ks; cases lams; simp; cases l1
    simp [e (by simp)]
  rw [f, map_map] at l2
  have j : gs.map (·.1) = lams := by
    clear f l1; induction lams generalizing gs with
    | nil => cases gs; rfl; cases l2
    | cons _ _ i => cases gs; cases l2; obtain ⟨a, b⟩ := cons.inj l2; obtain ⟨_, -, a⟩ := Option.map_eq_some_iff.1 a; rw [map_cons, i _ b, ← a]
  refine ⟨?_, fun q u => ?_⟩
  · have l3 := congrArg (map fun a => (z.keys.getD k.place 0, a.getD 0)) l1; simp only [map_map, ← j] at l3 ⊢
    exact l3.symm
  · obtain ⟨g, u', rfl⟩ := mem_map.1 u
    obtain ⟨_, -, c⟩ := mem_map.1 (l2 ▸ mem_map_of_mem (f := some) u'); obtain ⟨_, c', rfl⟩ := Option.map_eq_some_iff.1 c; exact ⟨_, c', rfl⟩
theorem text_inv {P d sn k en z t} (a : text net o P d sn k en (some z) = some t) (w : k.single = true → z = single net sn k.label ∧ k.place = 0) : t = z ∧ z.keys.getD k.place 0 = pkOf net sn (lab net k.label z.less) := by
  unfold text at a; split at a; cases a; split at a <;> rename_i u
  · cases a; obtain ⟨rfl, q⟩ := w u; exact ⟨rfl, by rw [q]; rfl⟩
  · obtain ⟨p, q⟩ := Option.filter_eq_some_iff.1 a; cases p; simp only [Bool.and_eq_true, beq_iff_eq] at q; exact ⟨rfl, by rw [getD_eq_getElem?_getD, q.2]; rfl⟩
theorem pressF_sigs {W} [DecidableEq W] {o : Ops W} {P d sd R one sole chk k en ln own q x r} (on : ∀ k, P.off k = false) (h : pressF o P d sd R one sole chk k en ln own ⟨q, [], none, false⟩ x = some r) :
    r.2.1.map (·.2) = ((some q).filter (·.tau.isNone)).toList.map (·.msg o P) ∧ (own = true → x.isSome → r.2.2 = some (q.hd.m o P)) := by
  simp only [pressF, signF, on, Option.bind_eq_bind, Option.bind_eq_some_iff] at h; obtain ⟨-, -, h⟩ := h
  split at h <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
  · obtain ⟨_, ⟨_, -, rfl⟩, -, -, _, -, -, -, _, ⟨-, rfl⟩, -, -, rfl⟩ := h; exact ⟨by cases e : q.tau <;> simp [Option.filter, e], by simp +contextual⟩
  · obtain ⟨_, rfl, -, -, _, -, -, -, _, ⟨-, rfl⟩, -, -, rfl⟩ := h; exact ⟨by cases e : q.tau <;> simp [Option.filter, e], by simp_all⟩
def SlhOk (n : TransparentLane.Prim) := ∀ sn l m r, n.verify (Codec.toLE 32 (TransparentLane.pkOf n sn l)) (TransparentLane.lctx n) (Codec.toLE 32 m) (n.sign (TransparentLane.sec n sn l 0) (TransparentLane.sec n sn l 1) (Codec.toLE 32 (TransparentLane.pkOf n sn l)) (TransparentLane.lctx n) (Codec.toLE 32 m) r) = true
theorem run_sigs (sl : SlhOk net) {T sn b k en v mo m cl y x t zk ks rn r} (e : ks ≠ [] → mo = some m) (w : k.single = true → ltx t zk = single net sn k.label ∧ k.place = 0)
    (h : SingleDevice.Lq.run net o T c sn b k en v mo cl ⟨y, x, [], ltx t zk, ks, rn⟩ = some r) :
    r.2.map (·.1) = (ks.map (lamOf net (view net o ⟨1, t, 0, 0, zk⟩ (k.view o (acctSeed net sn))))).map (zk.getD k.place 0, ·) ∧
    ∀ e ∈ r.2, ∃ g, laneMsg c y x m v e.1.2 = some g ∧ net.verify (Codec.toLE 32 (zk.getD k.place 0)) (lctx net) (Codec.toLE 32 g) e.2 = true := by
  obtain ⟨_, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨u, v⟩ := lane_sigs e (Option.filter_eq_some_iff.1 h).1
  cases ks; · rw [map_eq_nil_iff.1 u]; exact ⟨rfl, nofun⟩
  rw [SingleDevice.Lq.text, ite_eq_right (by simp)] at a; obtain ⟨rfl, e2⟩ := text_inv a w
  refine ⟨u.trans (by rw [map_map]; rfl), fun q m => ?_⟩; obtain ⟨g, i, j⟩ := v q m; refine ⟨g, i, ?_⟩; rw [j, e2, show zk.getD k.place 0 = _ from e2]; exact sl _ _ _ _
end
def LaneOk (k : AK) (cf : Conf) (pl y : Nat) (z : FixedLane.Sc) (m : W) (v : Int) (ls : List ((Nat × Nat) × Bytes)) : Prop := let pk := k.zk.getD pl 0
  ls.map (·.1) = ((secLeaves z).map (lamOf FixedLane.prim (k.lane cf.d))).map (pk, ·) ∧ ∀ e ∈ ls, ∃ g, TransparentLane.laneMsg FixedLane.cz y z m v e.1.2 = some g ∧ FixedLane.prim.verify (Codec.toLE 32 pk) (TransparentLane.lctx FixedLane.prim) (Codec.toLE 32 g) e.2 = true
theorem run_good (sl : SlhOk FixedLane.prim) {x} (w : Own cf s x) {b y z rn v mo m cl r} (e : secLeaves z ≠ [] → mo = some m)
    (h : SingleDevice.Lq.run FixedLane.prim cf.d.o cf.tb FixedLane.cz s.sn b x.c x.en v mo cl ⟨y, z, [], ltx x.c.t.toNat x.k.zk, secLeaves z, rn⟩ = some r) : LaneOk x.k cf x.c.place y z m v r.2 := by
  rw [← w.t] at h; have u := run_sigs sl e w.one h; rw [← w.vr] at u; exact u
/-- an honest member's answer is kept -/
theorem good_complete (sl : SlhOk FixedLane.prim) {a : Ora} {ks p rd x co g r} (sg : ∀ m, let z := x.c.seed cf.d.o s.w; ver cf a (rd.at p x) (s.kl z).1 m (s.sign z m ((req a ks p rd x).row cf) co) = true) (w : Own cf s x) (k : ks[p.act.acct]? = some x.k) (lk : ∀ y, a.lok y = true) (qu : p.quo.all (·.contains x.c.place) = true) (zk : ∀ i ∈ p.sec.toList.flatMap secLeaves, x.c.place < x.k.zk.length)
    (pl : (p.plan.any (·.q.tau.isNone) ∨ p.sec.toList.flatMap secLeaves ≠ []) ∧ ∀ y ∈ p.plan, (ChainCircuits.sign cf.d.o (parOf cf y.q.hd.branch) byWord (fun _ _ => true) x.k.au y.q).isSome)
    (par : ∀ B ∈ cf.tb.dev, ∀ q : SReq W, B.par.branch = q.hd.branch → q.msg cf.d.o B.par = q.msg cf.d.o (parOf cf q.hd.branch) ∧ q.hd.m cf.d.o B.par = q.hd.m cf.d.o (parOf cf q.hd.branch))
    (h : dPress cf s (req a ks p rd x) co = some (g, r)) : good cf a ks p rd x r = true := by
  simp only [dPress, Option.bind_eq_some_iff] at h; obtain ⟨⟨z, r⟩, ⟨⟨br, ak⟩, h, b⟩, c⟩ := h
  cases r <;> cases c; rename_i ps ls; obtain ⟨B, -, b⟩ := Option.bind_eq_some_iff.1 (dev_inv b)
  suffices u : ps.map (·.2) = (((p.plan.map (·.q)).filter (·.tau.isNone)).toList.map fun q => q.msg cf.d.o (parOf cf q.hd.branch)) ∧
      match p.sec with | none => ls = [] | some z => LaneOk x.k cf x.c.place p.y z (txOf cf (p.plan.map (·.q)) p.sec) (((p.plan.map (·.q)).map (toInt ·.hd.vbal)).getD 0) ls by
    obtain ⟨e, n⟩ := Option.map_eq_some_iff.1 w.key.1; have l := congrArg length u.1
    have pl' : (!((ps.map (·.2)).isEmpty && ((p.sec.toList.flatMap secLeaves).map (lamOf FixedLane.prim (x.k.lane cf.d))).isEmpty)) = true ∧ ((p.plan.map (·.q)).all fun q => (ChainCircuits.sign cf.d.o (parOf cf q.hd.branch) byWord (fun _ _ => true) (x.c.avk cf.d.o cf.dq s.w) q).isSome) = true := by
      rw [u.1, ← w.au]; revert pl; generalize p.sec.toList.flatMap secLeaves = z; cases p.plan <;> simp +contextual [Option.filter, or_imp]
    simp only [good, k, Option.any_some, sgOf, req, ← u.1, n.1, n.2, w.key.2, w.au, Bool.and_eq_true, beq_iff_eq, all_eq_true, map_map]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨qu, pl'.1⟩, fun i m => decide_eq_true (zk i m)⟩, pl'.2⟩, trivial⟩, rfl⟩, by cases ps <;> rfl⟩, ?_⟩, ?_⟩, ?_⟩
    · rcases ps with _ | ⟨_, _ | _⟩; nofun; simpa [req] using sg _; generalize Option.filter _ _ = o at l; cases o <;> simp at l
    · have := u.2; split at this <;> rename_i e; simp [e, this]; simpa [e, Function.comp_def] using this.1
    · have := u.2; split at this <;> rename_i e; simp [this]
      intro y m; obtain ⟨y, m', rfl⟩ := mem_map.1 m; obtain ⟨_, c, d⟩ := this.2 y m'; rw [e] at c ⊢; simp only [Option.bind_some, c, lk, Bool.and_true]; exact d
  simp only [Rq.ask, req] at h; generalize p.plan.map (·.q) = q at h ⊢; cases q
  · obtain ⟨l, h', c⟩ := Option.map_eq_some_iff.1 h; cases c; obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 h').1
    obtain ⟨t, c, d⟩ := Option.map_eq_some_iff.1 b; cases d; rw [e]; exact ⟨rfl, run_good sl w (fun _ => rfl) (Option.filter_eq_some_iff.1 c).1⟩
  · rename_i q; obtain ⟨ys, -, c⟩ := Option.map_eq_some_iff.1 h; cases c
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, SingleDevice.Ans.sigs.injEq] at b; obtain ⟨-, -, r, c, t, d, -, rfl, rfl⟩ := b
    obtain ⟨-, _, -, -, c, -⟩ := Table.press_inv c; obtain ⟨D, m, c⟩ := Option.bind_eq_some_iff.1 c
    have on := Table.dev_on D (mem_of_find?_eq_some m); obtain ⟨p1, p2⟩ := par D (mem_of_find?_eq_some m) q (by simpa using find?_some m)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at c; obtain ⟨-, -, r, c', _, -, rfl⟩ := c; obtain ⟨u, v⟩ := pressF_sigs on c'
    refine ⟨u.trans (by cases q.tau <;> simp [Option.filter, p1]), ?_⟩
    cases e : p.sec <;> rw [e] at d v; cases d; rfl
    simp only [Option.map_some, Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at d; obtain ⟨_, ⟨_, d', rfl⟩, rfl⟩ := d
    simpa [txOf] using run_good sl w (fun n => (v (by simpa [SingleDevice.own] using n) rfl).trans (congrArg _ p2)) d'
theorem enrol_own (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) {y i g x} (z : ∀ k ∈ (TransparentLane.single FixedLane.prim s.sn x.c.label).keys, (W4.ofNat k).toNat = k)
    (h : dEnrol cf s y = some (g, x) ∨ dOne cf s i = some (g, x)) : Own cf s x := by
  have f := h.imp_left fun h => And.intro (enrol_card dq h) h
  rcases f with ⟨⟨u, v, f⟩, h⟩ | h <;> obtain ⟨_, e, h⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨c, k⟩ := mkCd_inv dq h <;>
    obtain ⟨b, m, e⟩ := Option.bind_eq_some_iff.1 (dev_inv e) <;> replace m := (Option.filter_eq_some_iff.1 m).1 <;> obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.1 e <;> cases c <;>
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e1 <;> obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e <;> obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e <;>
    (first | replace e := (Option.ite_none_right_eq_some.1 e).2 | skip) <;> have e := (Prod.mk.inj (Option.some.inj e)).1.symm <;> refine ⟨by rw [k], by rw [k], by rw [k], ⟨?_, by rw [e]; rfl⟩, fun o => ?_⟩
  · rw [f]; exact (congrArg _ u).trans (by rw [v]; rfl)
  · rw [e] at o; cases o
  · rw [k, e]; rfl
  · refine ⟨?_, by rw [e]⟩; rw [k]; simp only [o, ite_true, nil_append, map_congr_left z, map_id']; rw [show x.c.t = 1 by rw [e]]; generalize FixedLane.prim = n; rfl
/-- the own device shows the host's string -/
theorem shw_str (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) {x h g} (w : Own cf s x) (e : dShw cf s x h = some g) : g.2 = strOf cf x.k h := by
  obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨b, m, c⟩ := SingleDevice.inv (dev_inv a); have q := dq b (at_mem m); replace m := Option.mem_def.1 m
  unfold strOf; generalize h.kind = k at c ⊢
  match k with
  | 0 => obtain ⟨-, V, v, r, u, rfl⟩ := c; simp only [putV, m, Option.bind_some, Option.mem_def.1 v, w.au, w.vr, ← q, Option.map_some, u]; cases V.1 <;> rfl
  | 2 => obtain ⟨-, -, rfl⟩ := c; simp [m, w.au, w.vr, ← q]
  | 1 | _ + 3 => obtain ⟨-, -, t, u, r, v, rfl⟩ := c; rw [← w.t] at u; obtain ⟨rfl, -⟩ := text_inv u w.one; rw [← w.vr] at v; rw [show ((x.k.lane cf.d).addr FixedLane.prim h.j 1).w = r from v.symm]; simp
/-- a host boots only from a copy with her name; it founds only with no name and no copy -/
theorem pick_named {nm cp r} (h : pickNamed cf nm cp = some r) : nm = r.map (rosName cf) ∧ cp.isSome = r.isSome ∧ ∀ y ∈ r, (keysR cf y).map (·.au) = nm.toList ∧ y.ks.length = cf.n := by
  unfold pickNamed at h; split at h; cases h; exact ⟨rfl, rfl, nofun⟩; rotate_left; cases h
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h; have := (Option.filter_eq_some_iff.1 e).2; simp only [Bool.and_eq_true, beq_iff_eq] at this; obtain ⟨-, rfl, n⟩ := this; exact ⟨rfl, rfl, by rintro _ ⟨⟩; exact ⟨rfl, n⟩⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.pick_named
#print axioms WalletNet.PlanLaws.shw_str
#print axioms WalletNet.PlanLaws.enrol_own
#print axioms WalletNet.PlanLaws.good_complete
#print axioms WalletNet.PlanLaws.press_release
#print axioms WalletNet.PlanLaws.one_spec
#print axioms WalletNet.PlanLaws.enrol_fits
#print axioms WalletNet.PlanLaws.keys1_spec
#print axioms WalletNet.PlanLaws.good_sound
