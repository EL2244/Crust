import WalletProgram.PaymentLive
/-! HUSH on the recursive design: off a clash no key leaves a device, field by field; what no list of calls can name is the premise RestH. -/
variable [WalletNet.Prims]
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.SingleDevice LedgerRules.Safe
variable (S : Setup)
def Pub (k : Prop) : Call → Prop
  | .kg _ | .lkg .. => True | .lane t _ => t < 240 | .pool t l => t ∈ [DomainTagNumber.tk, DomainTagNumber.kn, DomainTagNumber.kl, DomainTagNumber.au] ∨ t = DomainTagNumber.acc ∧ 3 < l.length ∨ k ∧ t = DomainTagNumber.key ∧ l[1]? = some (S.o.num (4 : Nat)) | _ => False
def Hid : Call → Prop | .ask .. => True | .lane t _ => 300 ≤ t | .pool t l => t = DomainTagNumber.acc ∧ l.length ≤ 3 ∨ t = DomainTagNumber.key ∧ l[1]? = some (S.o.num (5 : Nat)) | _ => False
def secX (s : W4) (ls : List W4) : List Call := let c (r : Nat) (l) := Call.pool DomainTagNumber.acc (sd S s :: S.o.num r :: l)
  ln 87 [s.toNat] :: c 3 [] :: ((range S.T.cap).map (fun i : Nat => c 0 [S.o.num i]) ++ ls.map (c 1 [·])) ++ ((seeds S s ls).flatMap (fun u => [.pool DomainTagNumber.key [u, S.o.num (5 : Nat), S.o.num S.b0.alg], .ask u true, .ask u false]) ++
    (labs S ls).flatMap fun l => [0, 1].map fun i => ln 84 [s.toNat, l, 1, i])
def viewX (v : W4) : List Call := [3, 7, 8].map (fun r : Nat => .pool DomainTagNumber.key [v, S.o.num r, S.o.num (0 : Nat)]) ++
  (S.T.m :: (DefaultFormat.all S.T.tab).map (·.s)).flatMap fun X => [0, 1, 2].map fun r : Nat => .pool DomainTagNumber.sk [v, X.par S.o, S.o.num r, S.o.num (0 : Nat)]
def leafX (s u : W4) (l : Nat) : List Call := let h (i : Nat) := [s.toNat, l, 1, i]
  [.kg (ChainCircuits.key S.o u 5 S.b0.alg), .pool DomainTagNumber.tk [(S.ask u).1, (S.ask u).2], .lkg (.ofNat (hN S.net 84 (h 0))) (.ofNat (hN S.net 84 (h 2))), ln 84 (h 0), ln 84 (h 2)]
def hushX (s : W4) : SingleDevice.Ask → List Call
  | .leaf l z => leafX S s (ChainCircuits.sub S.o (sd S s) 1 [l]) (lab S.net l z) | .one i => leafX S s (ChainCircuits.sub S.o (sd S s) 0 [S.o.num i]) 0
  | .share R => [.pool DomainTagNumber.acc (sd S s :: S.o.num (2 : Nat) :: R.label :: R.lz :: (val S.o).n R.t :: (R.quo S.o).lv S.o)] | _ => []
def Out (a : Cs) (k : Prop) (z : W4) : Prop := ∃ x ∈ a.list, Pub S k x ∧ x.val S = some z
variable {S} {a : Cs} {P : Prog (net S)} (V : DSpec P) (G : Env (net S)) (Y : Lst P)
def hushC : Cs := .join ((G.seeds.map (secX S · (G.grps.map (·.label))) ++ (acs V G Y).map (fun x => viewX S (x.vr S)) ++ (asks V G Y).map fun x => hushX S x.1 x.2).map ({ X := · }))
theorem hush_wf : (hushC V G Y).Wf S := .join (forall_mem_map.2 fun l m => ⟨nofun, nofun, nofun, by
  simp only [mem_append, mem_map] at m; rcases m with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨⟨_, x⟩, -, rfl⟩
  · simp only [secX, cons_append, forall_mem_cons, forall_mem_append, forall_mem_map, forall_mem_flatMap]; simp +decide [Call.form, ln]
  · simp only [viewX, forall_mem_append, forall_mem_map, forall_mem_flatMap]; simp +decide [Call.form]
  · cases x <;> simp +decide [hushX, leafX, Call.form, ln, Cs.list, hN, W4.ofNat_toNat]⟩)
theorem lam_one {x : Ac} {w} (u : w ∈ (view S.net S.o x.tx (x.vr S)).leaves.map (lw S.net)) : w = x.lam S := mem_singleton.1 u
variable {V G Y} (g : Good S a) (n : Safe.NumInj S.o)
theorem hushS (h : (hushC V G Y).Sub a) {l} (m : l ∈ G.seeds.map (secX S · (G.grps.map (·.label))) ++ (acs V G Y).map (fun x => viewX S (x.vr S)) ++ (asks V G Y).map fun x => hushX S x.1 x.2) : l ⊆ a.list :=
  fun _ u => mem_append_right _ ((h.of_join (mem_map_of_mem m)).X u)
theorem ln_val {t l} : (ln t l).val S = some (.ofNat (hN S.net t l)) := congrArg some (W4.ofNat_toNat _).symm
include g n
theorem out_sec {s ls k z} (c : secX S s ls ⊆ a.list) (o : Out S a k z) (e : z ≠ s) : z ∉ secret S s ls := fun m => by
  obtain ⟨x, u, p, v⟩ := o; have b := g.big x u (by cases x <;> first | rfl | exact p.elim) z v
  suffices ∃ y ∈ secX S s ls, Hid S y ∧ y.val S = some z by
    obtain ⟨y, w, q, r⟩ := this; have f := fun m => g.same x u y (c w) z m v r; have : S.o.num (4 : Nat) ≠ S.o.num (5 : Nat) := fun e => nomatch n _ _ (by decide) (by decide) e
    cases x <;> cases y <;> simp only [Pub, Hid] at p q <;> simp [Call.meet, DomainTagNumber.fin] at f p <;> grind
  simp only [secret, secX, cons_append, mem_cons, mem_append, mem_flatMap, not_mem_nil, or_false, e, false_or, mem_map] at m ⊢
  rcases m with rfl | rfl | ⟨w, m, rfl | rfl | rfl | rfl⟩ | ⟨l, m, i, j, rfl | rfl⟩
  · exact ⟨_, .inl rfl, by simp [ln, Hid], by simp [ln, Call.val, sd, acctSeed]⟩
  · exact ⟨_, .inr (.inl rfl), .inl ⟨rfl, by simp⟩, rfl⟩
  · replace m := mem_append.1 m; rcases m with m | m <;> replace m := mem_map.1 m <;> obtain ⟨i, m, rfl⟩ := m; exact ⟨_, .inr (.inr (.inl (.inl ⟨i, m, rfl⟩))), .inl ⟨rfl, by simp⟩, rfl⟩
    exact ⟨_, .inr (.inr (.inl (.inr ⟨i, m, rfl⟩))), .inl ⟨rfl, by simp⟩, rfl⟩
  · exact ⟨_, .inr (.inr (.inr (.inl ⟨w, m, .inl rfl⟩))), .inr ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨_, .inr (.inr (.inr (.inl ⟨w, m, .inr (.inl rfl)⟩))), trivial, rfl⟩
  · exact ⟨_, .inr (.inr (.inr (.inl ⟨w, m, .inr (.inr rfl)⟩))), trivial, rfl⟩
  · exact ⟨_, .inr (.inr (.inr (.inr ⟨l, m, i, j, rfl⟩))), Nat.le_refl 300, ln_val⟩
  · rw [W4.toNat_ofNat (by omega)] at b; omega
omit n in
theorem out_view {x : Ac} {z} (k : x.Ok S) (d : (x.calls S).Sub a) (c : viewX S (x.vr S) ⊆ a.list) (o : Out S a False z) : z ∉ viewW S (x.key S) := fun m => by
  obtain ⟨y, u, p, v⟩ := o
  suffices ∃ t l, .pool t l ∈ a.list ∧ t ∈ [DomainTagNumber.key, DomainTagNumber.vr, DomainTagNumber.sk] ∧ S.o.H t l = z by
    obtain ⟨t, l, w, q, r⟩ := this; have f := fun m => g.same y u _ w z m v (congrArg some r)
    cases y <;> simp only [Pub] at p <;> simp [Call.meet, DomainTagNumber.fin] at f p q <;> grind
  replace m := mem_cons.1 m; rcases m with rfl | m
  · cases e : x.c.single; exact ⟨_, _, Cs.pool (.inl (d.D (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), by simp, (k.many e).2.1.symm.trans (by simp [Ac.key, Ac.vr, Card.view, e])⟩
    exact ⟨_, _, Cs.pool (.inl (d.D (.tail _ (.head _)))), by simp, by simp [Ac.key, Ac.vr, Card.view, e]; rfl⟩
  replace m := mem_append.1 m; rcases m with m | m
  · replace m := mem_map.1 m; obtain ⟨r, m, rfl⟩ := m; exact ⟨_, _, c (mem_append_left _ (mem_map_of_mem m)), by decide, rfl⟩
  · replace m := mem_flatMap.1 m; obtain ⟨X, i, m⟩ := m; replace m := mem_map.1 m; obtain ⟨r, m, rfl⟩ := m; exact ⟨_, _, c (mem_append_right _ (mem_flatMap.2 ⟨X, i, mem_map_of_mem m⟩)), by decide, rfl⟩
omit g n
theorem leaf_out {s u l k} (c : leafX S s u l ⊆ a.list) : Out S a k (KL S u).1 ∧ Out S a k (KL S u).2 ∧ Out S a k (.ofNat (TransparentLane.pkOf S.net s.toNat l)) :=
  ⟨⟨_, c (.head _), trivial, rfl⟩, ⟨_, c (.tail _ (.head _)), .inl (.head _), rfl⟩, _, c (.tail _ (.tail _ (.head _))), trivial, by simp only [Call.val, W4.toNat_ofNat hN_lt]; rfl⟩
theorem ac_out {x : Ac} {k} (d : (x.calls S).Sub a) : Out S a k (x.c.tag S.o S.b0.d (sd S x.s)) ∧ Out S a k (x.key S).au ∧ Out S a k (.ofNat (x.lk S)) ∧ Out S a k (.ofNat (x.lam S)) :=
  ⟨⟨_, Cs.pool (.inl (inC d (.head _))), .inr (.inl ⟨rfl, by simp⟩), rfl⟩, ⟨_, Cs.pool (.inl (inC d (.tail _ (.head _)))), .inl (by simp), rfl⟩, ⟨_, inX d (.tail _ (.tail _ (.head _))), trivial, lk_val⟩,
    ⟨_, inX d (by simp [Ac.calls]), by simp [ln, Pub], ln_val⟩⟩
theorem one_out {s i} (d : ((ac1 S s i).calls S).Sub a) : Out S a True (ac1 S s i).c.root ∧ Out S a True ((ac1 S s i).vr S) := by
  refine ⟨?_, _, Cs.pool (.inl (d.D (.tail _ (.head _)))), .inr (.inr ⟨trivial, rfl, rfl⟩), rfl⟩; obtain ⟨p, q⟩ := append_subset.1 (append_subset.1 (append_subset.1 d.D).2).2
  have p := p (.tail _ (mem_append_right _ (.head _))); simp only [ac1, card1, Ac.quo, Quo.lv, map_cons, map_nil] at p q ⊢; generalize S.b0.d = e at q ⊢
  cases e; exact ⟨_, Cs.pool (.inl p), .inl (by simp), rfl⟩; exact ⟨_, Cs.pool (.inl (q (.head _))), .inl (by simp), rfl⟩
theorem msg_out (hh : S.c.P.h = hB S.net.H fun _ => true) {y z m v l n k} (h : laneMsg S.c y z m v l = some n) (b : ∀ mu ∈ Lane.hMu S.c.P (z.tx S.c y m v 0).eff, (Lane.tMsg, [mu, l]) ∈ a.B) : Out S a k (.ofNat n) := by
  simp only [laneMsg, Option.bind_eq_some_iff] at h; obtain ⟨-, -, -, -, mu, u, h⟩ := h; rw [hh] at h; rw [(hB_iff.1 h).2]
  exact ⟨ln Lane.tMsg [mu, l], Cs.lane (mem_map_of_mem (f := toW) (b mu u)), by simp [ln, Pub, Lane.tMsg], ln_val⟩
theorem sigs_lq {occ w A g ps ls e} (h : dv S occ w A = some (g, .sigs ps ls)) (m : e ∈ ls) : ∃ l, l ∈ A.2.lq := by
  obtain ⟨br, A⟩ := A; replace h := Option.bind_eq_some_iff.1 h; obtain ⟨b, -, h⟩ := h
  cases A <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, SingleDevice.Ans.sigs.injEq] at h
  · rename_i l; obtain ⟨-, -, _, -, t, d, -, -, rfl⟩ := h; cases l; cases d; cases m; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem part_inv {occ w br g l A} (h : dv S occ w (br, A) = some (g, .words l)) : match (generalizing := false) A with
    | .leaf lb z => let y := KL S (ChainCircuits.sub S.o (sd S w) 1 [lb]); l = [y.1, y.2, .ofNat (TransparentLane.pkOf S.net w.toNat (lab S.net lb z))] | .share R => l = [myShare S.o (sd S w) R] | _ => True := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; cases A <;> first | trivial | (cases (Option.ite_none_right_eq_some.1 h).2; rfl)
end LedgerRules.HushGames.OnceLinks
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
attribute [local irreducible] FixedLane.prim TransparentLane.laneMsg Codec.toLE
variable (cf : Conf) (X : Xt) (st : Bool)
def prW (l : List (W × W)) : List W := l.flatMap fun x => [x.1, x.2]
def cdW (d : Cd) : List W := d.en :: d.c.key :: [d.c.label, d.c.root, d.c.vr, d.c.lz, d.k.au, d.k.vr] ++ (prW d.k.ks ++ d.k.zk.map .ofNat)
/-- the word fields of a reply -/
def repF : ConsentProgram.Rep (env cf st) → List W
  | .part _ x => [x.a, x.b, .ofNat x.z] | .card d => cdW d | .pressed i g => i :: g.tx :: prW g.ss ++ g.ls.flatMap (fun s => [.ofNat s.1.1, .ofNat s.1.2]) | .shown => []
/-- words that the asker makes from the request alone -/
def reqF (q : (linkK cf X st).prog.Req) : List W := match q.2 with
  | .one i => [.z, cf.d.o.num i, .ofNat X.b0.alg] | .enrol r => cdW ⟨r.card (cf.for q.1 0) 0 .z, .z, r.ak (cf.for q.1 0)⟩ | .press i x => [i, txOf cf x.q x.sec, x.c.key] ++ x.q.toList.map (·.msg cf.d.o X.b0.par) | _ => [.z]
variable {cf X st} {F} (O : DOk (S := setup cf X) F) (dq : cf.dq = X.b0.d) (off : ∀ k, cf.d.P.off k = false) {G : HushGames.Env (netW cf X)} {U : Univ (linkK cf X st).prog}
variable {Y a} (I : U.In Y) (g : Good (setup cf X) a) (sb : (callsK (specK off) F G Y).Sub a) (sh : (hushC (specK off) G Y).Sub a)
include O dq I g sb sh
theorem fields_out {p q s y} (h : Drew U G p q s y) : ∀ z ∈ repF cf st y.1 ++ prW y.2, z ∈ reqF cf X st q ∨ Out (setup cf X) a (¬(q.2 matches .press ..)) z := by
  obtain ⟨r, w, m, co, pg, wc, d, -⟩ := h.1; have A : (w, (askK cf X st q co).2) ∈ asks (specK off) G Y := mem_flatMap.2 ⟨_, I.rq r, mem_flatMap.2 ⟨w, Option.mem_toList.2 m, mem_map_of_mem (I.word wc)⟩⟩
  have B := hushS sh (mem_append_right _ (mem_map_of_mem A)); have ct := fun k => card_tie O I g sb h m wc d (k := k); have AS := askS sb A; obtain ⟨an, -, f⟩ := (specK off).dev d; clear h
  obtain ⟨c, q⟩ := q; cases q <;> replace d := Option.map_eq_some_iff.1 d <;> obtain ⟨⟨u, v⟩, d, k⟩ := d <;> cases k
  case shw => nofun
  case press i x =>
    simp only [dPress, Option.bind_eq_some_iff] at d; obtain ⟨⟨z, r⟩, ⟨b, e, d⟩, j⟩ := d; cases r <;> cases j; replace d := dvK d; obtain ⟨c1, c2, c3, -⟩ := ask_inv e; have t := tx_eq (X := X) off e
    simp only [specK, askK, e, Option.getD_some] at ct AS f; obtain ⟨t0, mx, ox, rfl, k1, k2, k3, -, tx⟩ := ct _ c1; obtain ⟨_, u, -, ip, il⟩ := sigs_inv d; cases c1.symm.trans u; obtain ⟨-, o2, o3, o4⟩ := ac_out (k := ¬True) (acS sb mx)
    rename_i ps ls'
    have ms e (m : e ∈ ps) : e.2 ∈ x.q.toList.map (·.msg cf.d.o X.b0.par) := by
      obtain ⟨_, q, _, _, ea, B, -, _, -, -, -, rfl⟩ := ip e m; rcases c3 with ⟨_, _, _, n, j⟩ | ⟨_, -, j⟩ <;> cases ea.symm.trans j; rw [n]; exact mem_singleton.2 (by simp only [SReq.msg, msgOf, Hd.m, ChainCircuits.u, ChainCircuits.uN, B.on, X.b0.on])
    have ls e (m : e ∈ ls') l (ml : l ∈ b.2.lq) : e.1.1 = t0.lk (setup cf X) ∧ e.1.2 = t0.lam (setup cf X) := by
      obtain ⟨Q, D, T, mt, e1, e2⟩ := il e m l ml; obtain ⟨Z, eZ⟩ := Option.isSome_iff_exists.1 (f.lq l ml); rw [eZ] at mt
      obtain ⟨rfl, nz⟩ := tx Z (by revert ml; cases b.2 <;> rintro ⟨⟩ <;> exact eZ) Q D T mt; replace e1 : e.1.1 = t0.lk (setup cf X) := by rw [e1, k1, getD_eq_getElem?_getD, (ox.z nz).2.2.2, Option.getD_some]
      exact ⟨e1, by rw [k2] at e2; exact lam_one e2⟩
    simp only [repF, reqF, sigsK, sgOf, prW, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap, forall_mem_map, nil_append, not_mem_nil, false_imp_iff, implies_true, and_true, Option.mem_toList, Option.bind_eq_some_iff]
    refine ⟨.inl (.head _), .inl (.tail _ (.head _)), ⟨fun e m => ⟨.inr (by rw [show (cf.for c 0).dq = _ from dq]; exact k3 ▸ o2), .inl (.tail _ (.tail _ (.tail _ (ms e m))))⟩, fun e m => ?_⟩,
      fun e m => ⟨.inl (.tail _ (.tail _ (.head _))), .inl (.tail _ (.tail _ (.tail _ (ms e m))))⟩, fun e m n ⟨z, u, v⟩ => ?_⟩
    · obtain ⟨l, ml⟩ := sigs_lq d m; obtain ⟨e1, e2⟩ := ls e m l ml; exact ⟨.inr (e1 ▸ o3), .inr (e2 ▸ o4)⟩
    · have ml := c2.trans (congrArg (Option.map _) u); obtain ⟨e1, e2⟩ := ls e m _ ml; refine ⟨.inr (e1 ▸ o3), .inr (msg_out O.ok.lane.2.1 (y := x.y) (z := z) (m := (txK (setup cf X) b.2).1) (v := (txK (setup cf X) b.2).2) (l := e.1.2) ?_ fun mu j => ?_)⟩
      · rw [t]; exact v
      · exact AS.B (mem_flatMap.2 ⟨_, Option.mem_toList.2 ml, mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨mu, Option.mem_toList.2 j, mem_map.2 ⟨t0, mx, by rw [e2]⟩⟩))⟩)
  case leaf | share =>
    replace d := Option.bind_eq_some_iff.1 d; obtain ⟨⟨z, r⟩, d, e⟩ := d; cases r <;> cases e; have := part_inv (dvK d); dsimp only at this; subst this
    simp only [repF, prW, flatMap_nil, append_nil, forall_mem_cons, W4.ofNat_toNat, headD_cons, getD_cons_succ, getD_cons_zero]
    first | exact ⟨.inr (leaf_out B).1, .inr (leaf_out B).2.1, .inr (leaf_out B).2.2, nofun⟩ | exact ⟨.inr ⟨_, B (.head _), .inr (.inl ⟨rfl, by simp⟩), rfl⟩, .inl (.head _), .inl (.head _), nofun⟩
  all_goals obtain ⟨⟨z, r⟩, e, j⟩ := Option.bind_eq_some_iff.1 d; obtain ⟨rfl, k⟩ := mkCd_inv (dqs O dq c) j; obtain ⟨b, mb, i⟩ := SingleDevice.inv (dvK e); obtain ⟨e1, e2⟩ := O.same mb
  · obtain ⟨l, -, i⟩ := i; rw [e1, e2] at i; obtain ⟨i1, i2⟩ := Prod.mk.inj (SingleDevice.Ans.card.inj (Prod.mk.inj i).2); have S1 := acS sb (in1 m l); obtain ⟨o1, o2, o3, -⟩ := ac_out (k := ¬false = true) S1
    have t : True = ¬false = true := by simp
    obtain ⟨o4, o5⟩ := one_out S1; rw [t] at o4 o5; rw [repF, cdW, k, i2, i1, show (cf.for c 0).dq = _ from dq]; simp only [SingleDevice.card1, ite_true, TransparentLane.single, prW, nil_append, append_nil, flatMap_cons, flatMap_nil, map_cons, map_nil, cons_append, forall_mem_cons, W4.ofNat_toNat]
    exact ⟨.inr o1, .inr (leaf_out B).1, .inl (.tail _ (.head _)), .inr o4, .inl (O.z ▸ .head _), .inl (.tail _ (.tail _ (.head _))), .inr o2, .inr o5, .inr (leaf_out B).1, .inr (leaf_out B).2.1, .inr o3, nofun⟩
  · obtain ⟨c0, c1, c2⟩ := enrol_card (dqs O dq c) d; obtain ⟨-, -, i⟩ := i; obtain ⟨-, i2⟩ := Prod.mk.inj (SingleDevice.Ans.card.inj (Prod.mk.inj i).2); rw [e1] at i2
    have o := (enrol_own (i := 0) (s := sdK cf X w) (dqs O dq c) (forall_mem_singleton.2 (W4.toNat_ofNat (O.pk ..))) (.inl d)).key.1; obtain ⟨y, o, ky⟩ := Option.map_eq_some_iff.1 o
    rw [prW, flatMap_nil, append_nil]; refine forall_mem_cons.2 ⟨.inr (i2 ▸ (ac_out (acS sb (mem_append_right _ (mem_filterMap.2 ⟨_, A, rfl⟩)))).1), forall_mem_cons.2 ⟨.inl ?_, fun z u => .inl (.tail _ (.tail _ ?_))⟩⟩
    · exact mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨y, c2 ▸ mem_of_getElem? o, ky ▸ .head _⟩))
    · rw [c2, c1] at u; exact u
omit O dq I g sb sh in variable (G U) in
/-- LawH on the words that no call names: windows that are no field (signature bytes, lengths, halves of two fields), words made from the request alone, the seed word itself -/
def RestH : Prop := ∀ {p q s y sd}, Drew U G p q s y → G.seeds[p]? = some sd → ∀ z ∈ (linkK cf X st).prog.repW y.1 ++ prW y.2, z ∉ repF cf st y.1 ++ prW y.2 ∨ z ∈ reqF cf X st q ∨ z = sd →
  z ∈ (linkK cf X st).prog.reqW q ∨ z ∉ secret (setup cf X) sd (G.grps.map (·.label)) ∧ ((match s with | .pay .. | .addr .. => True | _ => False) → ∀ k, Hon U G k → z ∉ viewW (setup cf X) k)
theorem law_hush (r : RestH G U) : LawH U G := fun {_ q s y w} h m z u => by
  by_cases c : z ∉ repF cf st y.1 ++ prW y.2 ∨ z ∈ reqF cf X st q ∨ z = w; · have := r h m z u c; cases s <;> exact this
  simp only [not_or, Decidable.not_not] at c; have o := (fields_out O dq off I g sb sh h z c.1).resolve_left c.2.1
  refine .inr ⟨out_sec g O.pre.num (hushS sh (mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_of_getElem? m))))) o c.2.2, fun t k n => ?_⟩
  obtain ⟨x, v, ok, rfl, -⟩ := hon_ac (V := specK off) O I n; refine out_view g ok (acS sb v) (hushS sh (mem_append_left _ (mem_append_right _ (mem_map_of_mem v)))) ?_
  obtain ⟨c', q⟩ := q; have j := lawK_kind O off h; cases q <;> cases s <;> try (first | exact t.elim | exact j.elim)
  · obtain ⟨-, _, -, _, _, -, d, -⟩ := h.1; obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 d; cases e; cases c.1
  · simpa using o
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_hush
#print axioms LedgerRules.HushGames.OnceLinks.out_sec
#print axioms LedgerRules.HushGames.OnceLinks.out_view
#print axioms LedgerRules.HushGames.OnceLinks.hush_wf
