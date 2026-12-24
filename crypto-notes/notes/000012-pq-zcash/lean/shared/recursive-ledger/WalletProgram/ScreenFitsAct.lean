import WalletProgram.PlanLaws
import WalletProgram.ProgramOnNet
import WalletProgram.DeviceTies
import LedgerRules.ConsentApprovesSound
variable [WalletNet.Prims]
set_option maxHeartbeats 1600000
/-! LawP.fits on the recursive design: the screen says the act. No hash premise: the host has read the pages at Build. -/
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.ChainCircuits.TransparentLane List
def unk : Pg W → Pg W | .pg (.own v _) => .pg (.own v false) | x => x
theorem trips_unk (l : List (Pg W)) : trips (l.map unk) = trips l := by
  fun_induction trips l with
  | case1 _ _ _ _ i => exact congrArg (_ :: ·) i
  | case2 a r n i => rw [map_cons, trips, i]; intro f v t s e u; obtain _ | ⟨b, r⟩ := r; cases u; refine n f v t r ?_ ?_
                     · obtain (_ | _ | _ | _) | _ := a <;> cases e <;> rfl
                     · obtain (_ | _ | _ | _) | _ := b <;> cases u <;> rfl
  | case3 => rfl
theorem trips_app {b : List (Pg W)} (h : ∀ x ∈ b, ∀ t, x ≠ .pg (.text t)) (l : List (Pg W)) : trips (l ++ b) = trips l := by
  fun_induction trips l with
  | case1 _ _ _ _ i => exact congrArg (_ :: ·) i
  | case2 a r n i => rw [cons_append, trips, i]; intro f v t s e u; obtain _ | ⟨c, r⟩ := r; exact h _ (u ▸ mem_cons_self : _ ∈ [] ++ b) _ rfl; cases u; exact n f v t r e rfl
  | case3 => rw [nil_append]; fun_induction trips b with | case1 => exact absurd rfl (h _ (.tail _ (.head _)) _) | case2 _ _ _ i => exact i fun x m => h x (.tail _ m) | case3 => rfl
theorem page_unk {o P ys} : ∀ {l : List ((Note W × Int) × ChainCircuits.Shown W)}, (l.map fun y => (y.1, { y.2 with kept := false })).mapM (ChainCircuits.pageK o P ys) = (l.mapM (ChainCircuits.pageK o P ys)).map (·.map (·.map unk))
  | [] => rfl
  | y :: l => by
    have : ChainCircuits.pageK o P ys (y.1, { y.2 with kept := false }) = (ChainCircuits.pageK o P ys y).map (·.map unk) := by
      simp only [ChainCircuits.pageK, DefaultFormat.page]; cases find? _ ys <;> repeat' first | rfl | split
    rw [map_cons, mapM_cons, mapM_cons, this, page_unk]; cases ChainCircuits.pageK o P ys y; rfl; cases l.mapM (ChainCircuits.pageK o P ys) <;> rfl
theorem press_pages {o : Ops W} {A d sd R one sole tab ys c en ln own q x w B} (h : pressK o A d sd R one sole tab ys [] c en ln own ⟨q, [], none, false⟩ x = some w) (b : tab.find? (·.par.branch == q.hd.branch) = some B) :
    ∃ ls pp u ls' s, chkK o B.par A ys [] (c.avk o d sd) (c.view o sd) ⟨q, [], none, ln.isSome || own⟩ = some ls ∧
      (FReq.lines o B.par ⟨q, [], none, false⟩ (ls.map ({ · with kept := false }))).mapM (ChainCircuits.pageK o B.par ys) = some (map (map unk) pp) ∧
      w.2 = .pg (.acct (c.avk o d sd) c.label c.t.toNat c.n) :: (pp.flatten ++ ((Option.toList u).map (fun y : U × Bool => .pg (.own y.1 y.2)) ++ FReq.info o B.par ⟨q, [], none, false⟩ ls' s (laneKeys ln own))) := by
  simp only [pressK, b, Option.bind_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, map_nil, ite_self, append_nil] at h; obtain ⟨_, -, r, f, pp, g, rfl⟩ := h
  have : ∃ ls, chkK o B.par A ys [] (c.avk o d sd) (c.view o sd) ⟨q, [], none, ln.isSome || own⟩ = some ls ∧ r.1.2.2.2.2.1.map ({ · with kept := false }) = ls.map ({ · with kept := false }) := by
    obtain ⟨_, -, f⟩ := Option.bind_eq_some_iff.1 f; dsimp only at f
    split at f <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at f <;> obtain ⟨_, -, _, -, ls, e, _, -, _, -, _, -, rfl⟩ := f <;>
      exact ⟨ls, e, ext_getElem (by simp) fun _ _ _ => by simp⟩
  obtain ⟨ls, e, k⟩ := this; refine ⟨ls, pp, r.1.1.chg.map fun n => (_, _), _, _, e, ?_, by rw [Option.toList_map, map_map, cons_append, cons_append, append_assoc]; rfl⟩
  rw [← k, FReq.lines, ← map_take, ← map_drop, ← map_append, zip_map_right]; exact page_unk.trans (congrArg _ g)
variable {cf : Conf} {X : Xt}
/-- card d, under the device's seed, is a card of keys a -/
structure Mine (cf : Conf) (s : Sd) (d : Cd) (a : AK) : Prop where
  key : ∀ b ∈ cf.tb.rows, d.c.avk cf.d.o b.d s.w = a.au ∧ d.c.view cf.d.o s.w = a.vr
  n : d.c.single = true → d.c.n = 1
  z : ∀ b (l : SingleDevice.Lq), l.z = ltx d.c.t.toNat d.k.zk → ∀ z ∈ l.text FixedLane.prim cf.d.o s.sn b d.c d.en, z = ltx a.t a.zk ∧ a.zk ≠ [] ∨ z = ⟨0, 0, 1, 0, []⟩ ∧ a.zk = []
theorem lane_scr {s d a b vb m c r} {l : SingleDevice.Lq} (k : Mine cf s d a) (mb : b ∈ cf.tb.rows) (z : l.z = ltx d.c.t.toNat d.k.zk) (h : l.run FixedLane.prim cf.d.o cf.tb FixedLane.cz s.sn b d.c d.en vb m c = some r) :
    r.1.vin = l.x.vin ∧ r.1.exp = l.x.exp ∧ r.1.rest = l.x.vin + vb - Lane.vO l.x.outs ∧ r.1.named = l.x.outs.filter (a.zk.isEmpty || !(a.lane cf.d).own FixedLane.prim ·) := by
  obtain ⟨t, u, h⟩ := Option.bind_eq_some_iff.1 h; have h := (Option.filter_eq_some_iff.1 h).1
  simp only [devLane, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, -, _, -, _, -, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, ?_⟩; rw [show d.c.view _ (acctSeed ..) = _ from (k.key b mb).2]; rcases k.z b l z t u with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · simp [ltx, isEmpty_eq_false_iff.2 e, AK.lane]
  · simp [e]
theorem screen {k p a s d o rd co g sg z} (ka : k[p.act.acct]? = some a) (sy : p.says cf k = true) (fm : p.firm cf k = true) (ow : p.act.own = []) (m : Mine cf s d a)
    (h : dPress cf s (req o k p rd d) co = some (g, sg)) (r : OnceLinks.read (setup cf X) g = some z) : ∃ t, z = .pay t 0 ∧ t.src = a.au ∧
      t.to ~ p.act.lines cf ++ (p.act.outs.drop p.act.self).map (OnceLinks.toL (setup cf X)) ∧ t.out = p.act.out ∧ t.cap ≤ p.act.cap ∧
      (p.act.all = true → t.total = some p.act.amt) ∧ ∀ l, l ≤ t.till ↔ (∀ y ∈ p.plan, (p.till = 0 ∨ l ≤ p.till) ∧ l ≤ cf.d.hs.exp y.dr.x1.toNat) ∧ ∀ x ∈ p.sec, l ≤ x.exp - 1 := by
  have at' {br b} (h : cf.tb.at? br = some b) : b ∈ cf.tb.rows := mem_of_find?_eq_some (Option.filter_eq_some_iff.1 h).1
  simp only [Pl.says, ka, Option.any_some, Bool.and_eq_true, isPerm_iff, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at sy; obtain ⟨⟨⟨⟨⟨-, s1⟩, s2⟩, s3⟩, -⟩, s4⟩ := sy
  obtain ⟨y, h, e⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨q, ak, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨b, b1, h⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1
  have mb := at' (Option.filter_eq_some_iff.1 b1).1; rw [← s2]; unfold Rq.ask req at ak; unfold Pl.till; cases pp : p.plan <;> simp only [pp, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] at ak s3 s4 ⊢
  · obtain ⟨l, u, rfl⟩ := Option.map_eq_some_iff.1 ak; obtain ⟨x, v, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 u).1
    obtain ⟨w, h', rfl⟩ := Option.map_eq_some_iff.1 h; cases e; obtain ⟨c1, c2, c3, c4⟩ := lane_scr m mb rfl (Option.filter_eq_some_iff.1 h').1
    obtain ⟨-, r⟩ := Option.ite_none_right_eq_some.1 r; cases r; simp only [v, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, Option.map_some, Option.getD_some, Option.toList_some, flatMap_singleton] at s1 s3 s4 ⊢
    refine ⟨_, rfl, (m.key b mb).1, ?_, rfl, c3 ▸ s4.2, fun u => ?_, fun l => ?_⟩
    · simp only [OnceLinks.laneTo, Act.lines, s4.1, c4, map_nil, nil_append, ite_true, append_nil]; exact s1.map _
    · simpa [u, c1] using s3
    · simp [c2]
  · rename_i y0; obtain ⟨ys, u, rfl⟩ := Option.map_eq_some_iff.1 ak; obtain ⟨B, B1, s4⟩ := (Option.any_eq_true ..).1 s4; obtain ⟨G, G1, s4⟩ := (Option.any_eq_true ..).1 s4
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, br, w, pk, ls, l1, rfl⟩ := h; cases e; have br := beq_iff_eq.1 (gd br); rw [br] at u
    obtain ⟨b', b2, pk⟩ := Option.bind_eq_some_iff.1 pk; have pk := (Option.filter_eq_some_iff.1 pk).1; have mk := m.key b' (at' b2)
    simp only [Pl.firm, pp, Option.all_some, Bool.and_eq_true, beq_iff_eq] at fm; obtain ⟨-, ⟨⟨f1, f2⟩, -⟩, -⟩ := fm
    simp only [Bool.and_eq_true, isPerm_iff, all_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff, ow] at s4; obtain ⟨⟨⟨t1, t2⟩, t3⟩, ⟨⟨t4, t5⟩, t6⟩, t7⟩ := s4
    obtain ⟨l0, pp', uo, l', sv, c1, c2, c3⟩ := press_pages pk B1; clear pk h
    have ey : ((DefaultFormat.row cf.tb.tab y0.q.hd.branch).find? fun V => y0.q.hd.memo.head? == some (V.1.s.par cf.d.o)).bind (getYV cf.d.o p.ev ·.1) = some ys := by
      generalize (!cf.d.eo || _ || _) = j at u; cases j; (rw [find?_eq_none.2 (by simp)] at u; cases u); simpa only [Bool.and_true] using u
    have ow : ∀ (f : FixedLane.Sc → SingleDevice.Lq), (∀ z, (f z).ks = secLeaves z) → SingleDevice.own (p.sec.map f) = p.sec.any (!·.ins.isEmpty) := fun f e => by
      cases p.sec with | none => rfl | some z => simp only [SingleDevice.own, Option.map_some, Option.any_some, e, secLeaves]; cases z.ins <;> simp [eraseDups_cons]
    rw [ow _ fun _ => rfl] at c1 c3; erw [mk.1] at c1 c3; erw [mk.2] at c1
    rw [show ∀ (a b : Bool) (n : Nat), ((if (a && b) = true then some n else none).isSome || b) = b by intro a b n; cases a <;> cases b <;> rfl] at c1
    simp only [pagesOf, ey, c1, c2, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq, ← map_flatten] at G1; subst G1; generalize pp'.flatten = G at *
    have pg t : OnceLinks.page G t = [] := filterMap_eq_nil_iff.2 fun x m => by have := t2 _ (mem_map_of_mem m); cases x; rfl; cases this
    have ct (f : Pg W → Bool) (e : ∀ x, f x = true → ∃ v j, x = .pg (.own v j)) : G.countP f ≤ 1 := by
      rw [countP_map] at t3; exact Nat.le_trans (countP_mono_left fun x _ u => by obtain ⟨_, _, rfl⟩ := e x u; rfl) t3
    have mn : (y0.q.cells.map fun c => (c.x1.toNat : Int)).min? = some (y0.dr.x1.toNat : Int) := by
      obtain ⟨x, v, e⟩ := any_eq_true.1 f1; exact min?_eq_some_iff.2 ⟨mem_map.2 ⟨x, v, by rw [beq_iff_eq.1 e]⟩, forall_mem_map.2 fun x v => by rw [t7 x v]; exact Int.le_refl _⟩
    have pa (a b : List (Pg W)) t : OnceLinks.page (a ++ b) t = OnceLinks.page a t ++ OnceLinks.page b t := filterMap_append
    have po t : OnceLinks.page (uo.toList.map fun y => .pg (.own y.1 y.2)) t = [] := by cases uo <;> rfl
    rw [trips_unk] at t1; simp only [FReq.fees, Option.toList_none, map_nil, append_nil, Option.mem_toList] at t4
    simp only [FReq.info, FReq.fees, t6, t5, mn, f2.1, SReq.hi, f2.2, zip_nil_left, map_nil, Option.toList_none, append_nil, Option.toList_some, Option.isSome_none, Bool.false_eq_true, ite_false] at c3
    generalize hI : map _ y0.q.fee.toList ++ _ = I at c3; simp only [OnceLinks.read, c3, pa, pg, po, nil_append, flatMap_cons, flatMap_nil, countP_append] at r
    rw [trips_app (by subst hI; cases uo <;> cases y0.q.fee <;> simp)] at r; subst hI; cases fe : y0.q.fee <;> rw [fe] at r; cases r
    obtain ⟨-, r⟩ := Option.ite_none_right_eq_some.1 r; cases r; have t4 := t4 _ fe
    have kz : ∀ j : Bool, (laneKeys (if (d.c.single && j) = true then some d.c.label.toNat else none) j).countP (fun i : Int => i != -1 && (d.c.n != 1 || i != d.c.label.toNat)) = 0 := fun j => by
      have := m.n; cases j <;> cases e : d.c.single <;> simp_all [laneKeys]
    refine ⟨_, congrArg _ (by rw [kz]; generalize e : countP _ G = n; have : n ≤ 1 := e ▸ ct _ (by rintro ((_ | _ | _ | _) | _) <;> simp); cases uo <;> simp [OnceLinks.page] <;> omega), rfl, ?_⟩
    cases ps : p.sec <;> simp only [ps, Option.map_none, Option.map_some, Option.mapM_none, Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at l1 s1 s3 t4
    · subst l1; refine ⟨t1.append (s1.map _), rfl, t4, fun u => by simpa [u] using s3, fun l => ?_⟩
      split <;> simp [Nat.le_min] <;> omega
    · obtain ⟨_, ⟨v, l1, rfl⟩, rfl⟩ := l1; obtain ⟨c1, c2, c3, c4⟩ := lane_scr m mb rfl l1
      refine ⟨t1.append (by simpa [OnceLinks.laneTo, c4] using s1.map (OnceLinks.toL (setup cf X))), rfl, by simpa [c3] using t4, fun u => by simpa [u, c1] using s3, fun l => ?_⟩
      split <;> simp [Nat.le_min, c2] <;> omega
theorem mapM_eq {α β γ : Type} {f : α → Option β} {g : β → γ} {h : α → γ} (e : ∀ a b, f a = some b → g b = h a) : ∀ {l : List α} {r}, l.mapM f = some r → r.map g = l.map h
  | [], _, u => by cases u; rfl
  | _ :: _, _, u => by simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at u; obtain ⟨_, a, _, b, rfl⟩ := u; rw [map_cons, e _ _ a, mapM_eq e b]; rfl
theorem text_sh {net o P d sn k en z t} (s : k.single = false) (h : TransparentLane.text net o P d sn k en (some z) = some t) : t = z ∧ z.keys ≠ [] := by
  simp only [TransparentLane.text, s, Bool.false_eq_true, ite_false, Option.ite_none_left_eq_some, Option.filter_eq_some_iff, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨-, rfl, -, u⟩ := h; exact ⟨rfl, fun n => by simp [n] at u⟩
theorem mine_fit (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) {R d} (s) (h : fit cf R d = true) : Mine cf s d d.k := by
  obtain ⟨e, -, _, -, c, -⟩ := fit_spec h; have e := (cons.inj e).1; refine ⟨fun b m => by rw [dq b m, c, ← e]; simp only [Ro.ak, Card.avk, Card.view, Ro.card, Bool.false_eq_true, ite_false, and_self], by rw [c]; nofun, fun b l z t u => ?_⟩
  have sg : d.c.single = false := by rw [c]; rfl
  have u := Option.mem_def.1 u; unfold SingleDevice.Lq.text at u; split at u <;> rename_i v
  · cases u; refine .inr ⟨rfl, ?_⟩; rw [c] at v; rw [← e]; simp only [Bool.and_eq_true, beq_iff_eq] at v; exact if_pos v.1.2
  · rw [z] at u; obtain ⟨rfl, w⟩ := text_sh sg u; exact .inl ⟨congrArg (ltx · _) (by rw [c, ← e]; exact UInt64.toNat_ofNat' ..), w⟩
theorem mine_one (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) (pk : ∀ a b, pkOf FixedLane.prim a b < 2 ^ 256) {s y i g d} (sg : d.c.single = true) (h : dEnrol cf s y = some (g, d) ∨ dOne cf s i = some (g, d)) : Mine cf s d d.k := by
  have w := enrol_own dq (forall_mem_singleton.2 (W4.toNat_ofNat (pk _ _))) h; have e := (w.one sg).1
  refine ⟨fun b m => dq b m ▸ ⟨w.au.symm, w.vr.symm⟩, fun _ => ?_, fun b l z t u => .inl ⟨?_, fun n => by rw [n] at e; cases congrArg (·.keys) e⟩⟩
  · rcases h with h | h; rw [(enrol_card dq h).2.1] at sg; cases sg
    obtain ⟨_, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, -, -, rfl⟩ := SingleDevice.inv (dev_inv a); rw [← (Prod.mk.inj (SingleDevice.Ans.card.inj (mkCd_inv dq h).1)).1]; rfl
  · simp only [Option.mem_def, SingleDevice.Lq.text, TransparentLane.text, sg, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, Option.ite_none_left_eq_some, Option.some.injEq] at u; exact u.2.symm.trans e.symm
variable {st : Bool}
theorem is_act {k i y ln lg v x} (h : ConsentProgram.Is (linkK cf X st) k i y ln lg v x) : ∃ z ∈ actK cf X k i y ln lg v, ∃ f o g, x = { z with fee := f, only := o, again := g } := by
  induction h with
  | act h => exact ⟨_, h, _, _, _, rfl⟩
  | redo _ b r i => obtain ⟨z, m, _, _, _, rfl⟩ := i; exact ⟨z, m, _, _, _, by rw [(redo_spec r).2, (build_act (build_sane b).1).1]⟩
  | same _ _ _ _ i => obtain ⟨z, m, _, _, _, rfl⟩ := i; exact ⟨z, m, _, _, _, rfl⟩
theorem act_spec (mono : ∀ a b, a ≤ b → cf.d.hs.exp a ≤ cf.d.hs.exp b) {k i y ln lg v x} (h : actK cf X k i y ln lg v = some x) : (∀ a ∈ k[x.acct]?, a.au = y.src) ∧ x.own = [] ∧ x.cap = y.cap ∧ x.late = y.till ∧
    x.lines cf ++ (x.outs.drop x.self).map (OnceLinks.toL (setup cf X)) ~ y.to ∧ x.out = y.out ∧ (lg = false → x.life = 40) ∧ (∀ j < x.last, cf.d.hs.exp j ≤ y.till) ∧
    y.total.elim (!y.to.isEmpty || y.out != 0) fun t => x.all && x.amt == t := by
  simp only [actK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, partition_eq_filter_filter] at h; obtain ⟨a, h1, to', h2, outs, h3, _, g, rfl⟩ := h
  have g := gd g; simp only [Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at g; obtain ⟨⟨g0, g1⟩, g2⟩ := g
  refine ⟨fun b m => ?_, rfl, rfl, rfl, ?_, ?_, fun e => by simp [e], fun j m => Nat.le_of_not_lt fun n => ?_, ?_⟩
  · obtain ⟨l, u, -⟩ := findIdx?_eq_some_iff_getElem.1 h1; cases (getElem?_eq_getElem l).symm.trans m; simpa using u
  · let f (z : List W × Nat × List W) : To W := (OnceLinks.fpOf (setup cf X) z.1, z.2)
    have e : to'.map f = y.to := (mapM_eq (h := id) (fun t _ w => by obtain ⟨s, u, rfl⟩ := Option.map_eq_some_iff.1 w; exact Prod.ext (beq_iff_eq.1 (find?_some u :)) rfl) h2).trans (map_id _)
    rw [← e]; refine .trans (.of_eq ?_) ((perm_append_comm.trans (filter_append_perm (·.1.length == 3) to')).map f); rw [map_append]; congr 1
    · refine map_congr_left fun t m => ?_; have n : OnceLinks.outOf t.1 = none := by unfold OnceLinks.outOf; split; simp_all; rfl
      have := g0 t m; simp only [f, OnceLinks.fpOf, n]; exact Prod.ext rfl (Prod.ext rfl (by show _ ++ replicate _ _ = _; erw [Nat.sub_eq_zero_of_le this]; exact append_nil _))
    · refine mapM_eq (fun t _ w => ?_) h3; obtain ⟨s, u, rfl⟩ := Option.map_eq_some_iff.1 w; have v := Option.filter_eq_some_iff.1 u
      simp only [f, OnceLinks.fpOf, v.1]; exact Prod.ext rfl (Prod.ext rfl (List.isEmpty_iff.1 v.2).symm)
  · by_cases z : y.out = 0 <;> cases ln <;> cases e : y.total <;> cases isEmpty (filter _ to') <;> simp [Act.out, e, z] at g1 g2 ⊢ <;> omega
  · dsimp only at m; split at m; cases m
    have := (subperm_of_subset (l₂ := range j) ((nodup_range (n := y.till + 1)).filter (cf.d.hs.exp · ≤ y.till)) fun z u => mem_range.2 (Nat.lt_of_not_le fun q => by have := mono _ _ q; have := of_decide_eq_true (mem_filter.1 u).2; omega)).length_le
    rw [length_range] at this; exact Nat.not_le_of_lt m this
  · cases e : y.total <;> simp only [e, Option.elim] at g1 ⊢; exact g1
    by_cases z : y.out = 0 <;> cases ln <;> cases isEmpty (filter _ to') <;> simp [Act.all, z] at g1 g2 ⊢ <;> omega
/-- LawP.fits -/
theorem law_fits (dq : ∀ b ∈ cf.tb.rows, b.d = cf.dq) (pk : ∀ a b, pkOf FixedLane.prim a b < 2 ^ 256) (num : ∀ i < cf.tb.cap, (cf.d.o.num (i : Nat)).toNat = i) (mono : ∀ a b, a ≤ b → cf.d.hs.exp a ≤ cf.d.hs.exp b)
    {U : Univ (linkK cf X st).prog} {G g a k ch i y ln lg v x ins pl co p a' rd d u r z y' g'} (is : ConsentProgram.Is (linkK cf X st) k i y ln lg v x) (b : ((linkK cf X st).fn g').build a k ch x ins pl co = some p)
    (c : let F := (linkK cf X st).fn g; (∃ R, F.fit R d = true ∧ k = F.keysR R) ∨ (∃ l, F.keys1 l = some k ∧ ∀ e ∈ l, F.cdAcct e = F.cdAcct d → e = d) ∧ ∃ q s y, Drew U G u q s (.card d, y))
    (ac : ((linkK cf X st).fn g).cdAcct d = p.act.acct) (dr : Drew U G u (g.grp, .press r (req a' k p rd d)) z y') : ∃ s, z = .pay s 0 ∧ s.fits y = true ∧ (lg = false → s.till ≤ ch.length + 39 + 8) ∧
      ∀ l, (p.till = 0 ∨ l ≤ p.till) ∧ p.lives cf l = true → l ≤ s.till := by
  obtain ⟨fm, sy, -⟩ := build_firm (cf := cf.for _ _) b; replace fm : p.firm cf k = true := fm; replace sy : p.says cf k = true := sy; have sn := (Option.filter_eq_some_iff.1 b).2
  obtain ⟨pa, py, -⟩ := build_act (build_sane (cf := cf.for _ _) b).1; obtain ⟨x0, m0, _, _, _, rfl⟩ := is_act is; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := act_spec mono m0
  obtain ⟨-, sd, us, _, pg, -, dv, rd'⟩ := dr.1; obtain ⟨⟨_, sg⟩, dp, ⟨⟩⟩ := Option.map_eq_some_iff.1 dv; obtain ⟨ak, ka, s0⟩ := (Option.any_eq_true ..).1 sy
  have mi : Mine cf (sdK cf X sd) d ak := by
    rcases c with ⟨R, f, rfl⟩ | ⟨⟨l, f, un⟩, q, _, _, ⟨-, sd', us', _, _, -, dv, -⟩, -⟩
    · have := (fit_spec f).1; have w := mine_fit (cf := cf.for _ _) dq (sdK cf X sd) f; cases mem_singleton.1 (this ▸ (mem_of_getElem? ka : ak ∈ keysR _ R)); exact ⟨w.1, w.2, w.3⟩
    · cases us.symm.trans us'; obtain ⟨n, f⟩ := keys1_spec f; have lt := n ▸ (List.getElem?_eq_some_iff.1 ka).1; obtain ⟨e, m, sg, lb, f⟩ := f _ lt
      cases un e m (by rw [ac]; simp only [cdAcct, sg, lb]; simp; exact num _ lt); cases f.symm.trans ka
      obtain ⟨q, _ | _ | _ | _ | _ | _⟩ := q <;> obtain ⟨_, dw, e⟩ := Option.map_eq_some_iff.1 dv <;> cases e <;>
        first | exact let w := mine_one (cf := cf.for _ _) (i := 0) dq pk sg (.inl dw); ⟨w.1, w.2, w.3⟩ | exact let w := mine_one (cf := cf.for _ _) (y := ⟨[], [], [], []⟩) dq pk sg (.inr dw); ⟨w.1, w.2, w.3⟩
  obtain ⟨t, rfl, t1, t2, t3, t4, t5, t6⟩ := screen (cf := cf) ka sy fm (pa ▸ a2) mi dp rd'; have tt := (t6 _).1 (Nat.le_refl _)
  have tl (n : p.till ≠ 0) : t.till ≤ p.till := by
    cases e : p.plan; rotate_left; exact (tt.1 _ e).1.resolve_left n
    simp only [Pl.till, e]; cases w : p.sec; simp [Pl.firm, e, w] at fm; exact tt.2 _ w
  simp only [Pl.sane, pa, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, Option.any_eq_true] at sn s0 t2 t3 t4 t5 ka
  refine ⟨t, rfl, ?_, fun e => ?_, fun l h => (t6 l).2 ?_⟩
  · simp only [Pay.fits, Bool.and_eq_true, beq_iff_eq, isPerm_iff, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨t1.trans (a1 _ ka), t2.trans a5⟩, t3.trans a6⟩, a3 ▸ t4⟩, sn.1.2.elim (fun h => a4 ▸ Nat.le_trans (tl h.1) h.2) fun ⟨q, e, h⟩ => Nat.le_trans (tt.1 q e).2 (a8 _ h)⟩, ?_⟩
    cases e : y.total <;> simp only [e, Option.elim, Bool.and_eq_true, beq_iff_eq] at a9 ⊢; exact a9; exact a9.2 ▸ t5 a9.1
  · have := s0.1.2.resolve_left (· (a7 e)); have := tl this.1; omega
  · have := h.2; simp only [Pl.lives, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq] at this
    exact ⟨fun q e => ⟨h.1, this.1.2 q e⟩, fun q e => Nat.le_sub_one_of_lt (this.2 q e)⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_fits
