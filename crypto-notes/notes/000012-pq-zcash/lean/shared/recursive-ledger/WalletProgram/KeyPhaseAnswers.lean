import WalletProgram.HeldSentLate
import WalletProgram.HostKeys
import WalletProgram.KeyPhaseLaws
import LedgerRules.DeviceGiveStep
/-! LawQk on linkK: honest devices answer in the key phase and show addresses. -/
variable [WalletNet.Prims]
namespace LedgerRules.ChainCircuits.SingleDevice
open LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress List
variable {net : Prim} {o : Ops W4} {T : Table W4} {KL : W4 → W4 × W4} {c : Cf W4 Bytes} {occ} {sn : Nat} {br : U} {B : Branch W4} (tb : T.at? br = some B) {k en}
abbrev ans (net o T KL c occ sn br a) := (device net o T (fun _ => KL) c occ sn br a).filter (·.1.fit)
include tb
theorem ans_one {i} (l : i < T.cap) : (ans net o T KL c occ sn br (.one i)).isSome := by
  obtain ⟨-, -, a, cp, -⟩ := at_ok tb; have (x : W4) : x.toNat < 256 ^ 32 := x.toNat_lt
  simp [device, tb, Option.filter, Ask.alg, Ask.lq, Ask.card, Table.enrol, enrolK, DefaultFormat.enrol, enrol1, Table.tab, l, show i < 256 by omega, Screen.fit, Screen.rows, -Nat.reducePow, this]; decide
theorem row_ver {p x} : let V := ((DefaultFormat.row T.tab br)[p % (DefaultFormat.row T.tab br).length]?.map (·.1)); V.isSome ∧ ∀ y ∈ V, (DefaultFormat.ver B.par T.tab (y.s.idx x)).isSome := by
  obtain ⟨a, t⟩ := Option.filter_eq_some_iff.1 tb; have e := find?_some a; replace e := eq_of_beq e; have m := mem_of_find?_eq_some a
  have r : DefaultFormat.row T.tab br = B.memo := by
    simp only [DefaultFormat.row, Table.tab]; generalize T.rows = l at a; induction l with | nil => cases a | cons b l i => rw [find?_cons] at a; rw [map_cons, lookup_cons, BEq.comm]; cases h : b.par.branch == br <;> rw [h] at a; exact i a; cases a; rfl
  simp only [Table.ok, Branch.ok, Bool.and_eq_true, all_eq_true] at t; have n : 0 < B.memo.length := by have := (t.1.1 B m).1.2; cases h : B.memo <;> simp_all
  rw [r, getElem?_eq_getElem (Nat.mod_lt _ n)]; refine ⟨rfl, fun _ h => ?_⟩; cases h; rw [DefaultFormat.ver, e, r]; exact find?_isSome.2 ⟨_, getElem_mem (Nat.mod_lt p n), by simp only [PS.has, PS.idx, beq_iff_eq]; omega⟩
variable (mk : Made net (fun _ => KL) sn o B k) (tg : en = k.tag o B.d (acctSeed net sn)) (li : DefaultFormat.lim o B.par T.tab k = true)
include mk tg li
theorem ans_show : (ans net o T KL c occ sn br (.view k en)).isSome ∧ (∀ j, (DefaultFormat.ver B.par T.tab j).isSome → (ans net o T KL c occ sn br (.shw k en j)).isSome) ∧ (∀ j, j / 2 ^ 96 = 1 → (ans net o T KL c occ sn br (.shwM k en j)).isSome) ∧
    ∀ z t j, text net o B.par B.d sn k en z = some t → t.th' = 0 → t.abs = 0 → j < 2 ^ 96 → (ans net o T KL c occ sn br (.shwL k en z j)).isSome := by
  have w (x : W4) : x.toNat < 256 ^ 32 := x.toNat_lt; have s : k.single = false ∨ _ := (Bool.eq_false_or_eq_true k.single).symm.imp_right mk.2.2; obtain ⟨m1, m2, -⟩ := mk; subst tg
  refine ⟨?_, fun j v => ?_, fun j v => ?_, fun z t j u a b v => ?_⟩
  · simp [device, tb, Option.filter, Ask.alg, Ask.lq, Ask.card, m1, m2, s, li, Card.ok, Screen.fit, Screen.rows, -Nat.reducePow, w]; decide
  · obtain ⟨⟨V, f⟩, v⟩ := Option.isSome_iff_exists.1 v; have h := find?_some v
    cases V <;> simp only [Vs.s] at h <;> simp [device, tb, Option.filter, Ask.alg, Ask.lq, Ask.card, m1, m2, s, li, Card.ok, Screen.fit, Screen.rows, -Nat.reducePow, w, Table.shw, showK, DefaultFormat.shw, v, PS.shw, PD.shw, guard, h] <;> decide
  · simp [device, tb, Option.filter, Ask.alg, Ask.lq, Ask.card, m1, m2, s, li, Card.ok, Screen.fit, Screen.rows, -Nat.reducePow, w, Table.shwM, DefaultFormat.shwM, PS.shwM, v]; omega
  · simp [device, tb, Option.filter, Ask.alg, Ask.lq, Ask.card, m1, m2, s, li, Card.ok, Screen.fit, Screen.rows, -Nat.reducePow, w, showL, u, a, b, v, View.addr, hN]; omega
end LedgerRules.ChainCircuits.SingleDevice
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
variable {cf : Conf} {X : Xt} {st : Bool} {F} (O : DOk (S := setup cf X) F) (dq : cf.dq = X.b0.d) (off : ∀ k, cf.d.P.off k = false) {G : HushGames.Env (netW cf X)} {U : Univ (linkK cf X st).prog}
  (rw' : ∀ l, cf.tb.at? (cf.d.sel (cf.d.hi l)).P.branch = some (OnceLinks.br (setup cf X) l))
def cd1 (S : Setup) (s : W) (i : Nat) : Cd := ⟨(ac1 S s i).c, (ac1 S s i).c.tag S.o S.b0.d (sd S s), akOf S (ac1 S s i)⟩
theorem mkCd_of {c s ks zk k e z a w t} (v : dev c s (br0 c) (.view k e) = some (z, .words (a :: w :: t))) : ∃ kk, ∀ y, mkCd c s ks zk (y, .card (k, e)) = some ((y, []), ⟨k, e, kk⟩) := ⟨_, fun _ => by rw [mkCd, v]⟩
theorem mapM_some {α β} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl | a :: l, h => by simp [h a (.head _), mapM_some fun x m => h x (.tail _ m)]
/-- a device that holds the card shows every address that the host asks -/
theorem shw_ans {g s d l tip x co i z k p} (m : G.seeds[p]? = some s) (e : addr cf k l tip x co = some (i, z)) {B} (tb : cf.tb.at? (cf.d.sel (cf.d.hi l)).P.branch = some B) (mk : DevicePress.Made FixedLane.prim (fun _ => KL (setup cf X)) s.toNat cf.d.o B d.c)
    (tg : d.en = d.c.tag cf.d.o B.d (sd (setup cf X) s)) (li : DefaultFormat.lim cf.d.o B.par cf.tb.tab d.c = true) (tx : z.kind = 3 → ∃ t zk, TransparentLane.text FixedLane.prim cf.d.o B.par B.d s.toNat d.c d.en (ltx d.c.t.toNat d.k.zk) = some (ltx t zk)) :
    let a := d.c.avk cf.d.o B.d (sd (setup cf X) s); ∃ f w y, ConsentProgram.Ans (linkK cf X st) G p (g, .shw d z) (.addr a f w (d.c.n == 1, if d.c.n == 1 then d.c.label else a)) y := by
  obtain ⟨-, a1, a2, a3⟩ := SingleDevice.ans_show (c := FixedLane.cz) (occ := occ (cf.for g 0) (sdK cf X s) []) tb mk tg li; obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.1 e; obtain ⟨-, rfl⟩ := Prod.mk.inj e
  have v y : (DefaultFormat.ver B.par cf.tb.tab ((prefV cf.tb.tab (cf.d.sel (cf.d.hi l)).P.branch (x / 64 % 4)).s.idx y)).isSome := by
    obtain ⟨u, v⟩ := SingleDevice.row_ver (p := x / 64 % 4) (x := y) tb; obtain ⟨V, u⟩ := Option.isSome_iff_exists.1 u; rw [prefV, u]; exact v V u
  have f {br A} (hb : cf.tb.at? br = some B) (u : (dev (cf.for g 0) (sdK cf X s) br A).isSome) : ∃ y, dev (cf.for g 0) (sdK cf X s) br A = some y ∧ SingleDevice.Inv FixedLane.prim cf.d.o cf.tb (KL (setup cf X)) FixedLane.cz s.toNat B y A :=
    let ⟨y, u⟩ := Option.isSome_iff_exists.1 u; let ⟨_, p, q⟩ := SingleDevice.inv (dev_inv u); ⟨y, u, Option.some.inj (hb.symm.trans p) ▸ q⟩
  have r {h : Sh} {y t} (u : dShw (cf.for g 0) (sdK cf X s) d h = some y) (v : OnceLinks.read (setup cf X) y = some t) : ConsentProgram.Ans (linkK cf X st) G p (g, .shw d h) t (.shown, []) := fun _ m' _ => by
    cases m.symm.trans m'; exact ⟨y, congrArg (Option.map _) u, v⟩
  split at tx
  iterate 2 simp only [DefaultFormat.issue, PS.issue]; generalize Ops.H _ DomainTagNumber.sk _ = y; obtain ⟨_, u, -, _, -, _, -, rfl⟩ := f (A := .shw ..) tb (a1 _ (v y)); exact ⟨_, _, _, r (congrArg (Option.map _) u) rfl⟩
  · obtain ⟨_, u, -, -, rfl⟩ := f (A := .shwM _ _ (DefaultFormat.mintD cf.d.o cf.tb.tab b.vr co tip)) tb (a2 _ (by simp only [DefaultFormat.mintD]; omega)); exact ⟨_, _, _, r (congrArg (Option.map _) u) rfl⟩
  · obtain ⟨_, _, tx⟩ := tx rfl; obtain ⟨_, u, -, -, _, t, _, -, rfl⟩ := f (A := .shwL ..) tb (a3 _ _ ((hh "lane-j" [key cf.d.o b.vr 7 0, co, tip]).toNat % 2 ^ 96) tx rfl rfl (Nat.mod_lt _ (by decide))); cases tx.symm.trans t; exact ⟨_, _, _, r (congrArg (Option.map _) u) rfl⟩
include O
theorem made1 {s i br B} (tb : cf.tb.at? br = some B) (l : i < cf.tb.cap) : let d := cd1 (setup cf X) s i
    DevicePress.Made FixedLane.prim (fun _ => KL (setup cf X)) s.toNat cf.d.o B d.c ∧ d.en = d.c.tag cf.d.o B.d (sd (setup cf X) s) ∧ DefaultFormat.lim cf.d.o B.par cf.tb.tab d.c = true := by
  obtain ⟨e1, e2⟩ := O.same tb; have := (DevicePress.at_ok tb).2.2.1; unfold DevicePress.Made; rw [e1, e2] at *
  exact ⟨⟨W4.toNat_ofNat (by omega), rfl, fun _ => rfl⟩, rfl, Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨i, mem_range.2 l, beq_self_eq_true _⟩))⟩
theorem at0 (g) : cf.tb.at? (br0 (cf.for g 0)) = some X.b0 := by
  have h : cf.tb.rows.head? = some X.b0 := O.ok.tab.2.1; have k : cf.tb.ok = true := O.ok.tab.1; simp only [Table.at?, br0, Conf.for, h, k]; cases e : cf.tb.rows <;> simp_all
theorem acct1 {s i} (l : i < cf.tb.cap) (b) : ((linkK cf X st).fn0 none b).cdAcct (cd1 (setup cf X) s i) = i := by
  have c8 : cf.tb.cap = 8 := O.ok.tab.2.2.2.2; show W4.toNat ((setup cf X).o.num i) = i; rw [O.num i (by omega), W4.toNat_ofNat (by omega)]
include dq
theorem dOne_eq {g s i} (l : i < cf.tb.cap) : ∃ y, dOne (cf.for g 0) (sdK cf X s) i = some (y, cd1 (setup cf X) s i) ∧ OnceLinks.read (setup cf X) y = some (.one i (cd1 (setup cf X) s i).k.au) := by
  have tb := at0 O g; obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (SingleDevice.ans_one (net := FixedLane.prim) (o := cf.d.o) (KL := KL (setup cf X)) (c := FixedLane.cz) (occ := occ (cf.for g 0) (sdK cf X s) []) (sn := s.toNat) tb l)
  obtain ⟨_, p, -, -, rfl⟩ := SingleDevice.inv (Option.filter_eq_some_iff.1 u).1; cases tb.symm.trans p; obtain ⟨m1, m2, m3⟩ := made1 O (s := s) tb l
  obtain ⟨⟨z, r⟩, v⟩ := Option.isSome_iff_exists.1 (SingleDevice.ans_show (c := FixedLane.cz) (occ := occ (cf.for g 0) (sdK cf X s) []) tb m1 m2 m3).1
  obtain ⟨a, w, t, rfl⟩ : ∃ a w t, r = .words (a :: w :: t) := by
    obtain ⟨_, -, v⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 v).1; exact ⟨_, _, _, (Prod.mk.inj (Option.some.inj (Option.ite_none_right_eq_some.1 v).2)).2.symm⟩
  obtain ⟨kk, j⟩ := mkCd_of (c := cf.for g 0) (s := sdK cf X s) (ks := []) (zk := []) (k := (cd1 (setup cf X) s i).c) (e := (cd1 (setup cf X) s i).en) v
  have k := (mkCd_inv (dqs O dq g) (j z)).2; refine ⟨_, Option.bind_eq_some_iff.2 ⟨_, u, (j _).trans (congrArg (fun x => some (_, Cd.mk _ _ x)) (k.trans ?_))⟩, congrArg (fun n => some (Scr.one n _)) (acct1 (st := false) O (s := s) l 0)⟩
  have z l : ∀ k ∈ (TransparentLane.single FixedLane.prim (sdK cf X s).sn l).keys, (W4.ofNat k).toNat = k := forall_mem_singleton.2 (W4.toNat_ofNat (O.pk ..))
  rw [map_congr_left (z _), map_id', show (cf.for g 0).dq = _ from dq]; rfl
theorem gave1 {p s d b} (m : G.seeds[p]? = some s) (h : ConsentProgram.Gave (linkK cf X st) U G p d) (l : ((linkK cf X st).fn0 none b).cdAcct d < cf.tb.cap) : ∃ i < cf.tb.cap, d = cd1 (setup cf X) s i := by
  obtain ⟨⟨g, q⟩, _, _, ⟨-, w, m', c, pg, -, h, -⟩, -⟩ := h; cases m.symm.trans m'; cases q <;> replace h := Option.map_eq_some_iff.1 h <;> obtain ⟨⟨u, v⟩, h, k⟩ := h <;> cases k
  · obtain ⟨_, f, -⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, i, -⟩ := SingleDevice.inv (dvK f); obtain ⟨_, e, -⟩ := dOne_eq O dq (g := g) (s := s) i; exact ⟨_, i, (Prod.mk.inj (Option.some.inj (h.symm.trans e))).2⟩
  · have c8 : cf.tb.cap = 8 := O.ok.tab.2.2.2.2; change (if _ && !(Cd.c _).single then 999 else _) < _ at l; rw [(enrol_card (dqs O dq g) h).2.1, if_pos (by rfl)] at l; omega
omit O dq
variable (cf X) in
def oneC (G : HushGames.Env (netW cf X)) : Cs := .join (G.seeds.flatMap fun s => (range cf.tb.cap).map fun i => { X := [ln 4 [1, (ac1 (setup cf X) s i).lk (setup cf X)]] })
theorem far1 {S : Setup} {F a s i j} (O : DOk (S := S) F) (g : OnceLinks.Good S a) (p : ((ac1 S s i).calls S).Sub a) (q : ((ac1 S s j).calls S).Sub a) (p' : ln 4 [1, (ac1 S s i).lk S] ∈ a.list) (q' : ln 4 [1, (ac1 S s j).lk S] ∈ a.list)
    (li : i < S.T.cap) (lj : j < S.T.cap) : let x := ac1 S s i; let y := ac1 S s j
    (x.key S).au = (y.key S).au ∨ W4.ofNat (TransparentLane.view S.net S.o x.tx (x.vr S)).rho = .ofNat (TransparentLane.view S.net S.o y.tx (y.vr S)).rho → i = j := fun h => by
  have u := (okAcct O (s := s) li).1; have v := (okAcct O (s := s) lj).1; have := O.ok.tab.2.2.2.2; refine O.pre.num _ _ (by omega) (by omega) ?_; have k e := (lk_eq g O.pre p q u v e).2.1; have b := O.pk
  rcases h with h | h; exact (key_eq g O.pre p q u v h).2.2.2.1
  · replace h : (ac1 S s i).lam S = (ac1 S s j).lam S := by have := congrArg W4.toNat h; erw [W4.toNat_ofNat Safe.hN_lt, W4.toNat_ofNat Safe.hN_lt] at this; exact this
    have h := (ln_inj g (inX p (by simp [Ac.calls])) (inX q (by simp [Ac.calls])) h).2 (forall_mem_cons.2 ⟨show 1 < _ by decide, Safe.lt2 Safe.hN_lt (by decide)⟩) (forall_mem_cons.2 ⟨show 1 < _ by decide, Safe.lt2 Safe.hN_lt (by decide)⟩)
    exact k (cons.inj (cons.inj ((ln_inj g p' q' (cons.inj (cons.inj h).2).1).2 (Safe.lt2 (by decide) (b ..)) (Safe.lt2 (by decide) (b ..)))).2).1
variable {Y a} (g : OnceLinks.Good (setup cf X) a) (sb : (callsK (specK (st := st) off) F G Y).Sub a) (s1 : (oneC cf X G).Sub a)
include O dq rw' g sb s1
theorem law_keys1 {p s} (m : G.seeds[p]? = some s) {b l} (h : ConsentProgram.Set1 (linkK cf X st) U G p b l) : ∃ k, ((linkK cf X st).fn0 none b).keys1 l = some k ∧
    (∀ l', ConsentProgram.Set1 (linkK cf X st) U G p b l' → ((linkK cf X st).fn0 none b).keys1 l' = some k) ∧ ∀ d ∈ l, let i := ((linkK cf X st).fn0 none b).cdAcct d
      ConsentProgram.Shw (linkK cf X st) U G none k (OnceLinks.one (setup cf X) s i).au (true, cf.d.o.num i) i p d := by
  have c8 : cf.tb.cap = 8 := O.ok.tab.2.2.2.2
  have x4 {i} (l : i < cf.tb.cap) : ln 4 [1, (ac1 (setup cf X) s i).lk (setup cf X)] ∈ a.list := mem_append_right _ ((s1.of_join (mem_flatMap.2 ⟨s, mem_of_getElem? m, mem_map_of_mem (mem_range.2 l)⟩)).X (.head _))
  have far {i j} (li : i < cf.tb.cap) (lj : j < cf.tb.cap) := far1 O g (acS sb (in1 m li)) (acS sb (in1 m lj)) (x4 li) (x4 lj) li lj
  have A l (h : ConsentProgram.Set1 (linkK cf X st) U G p b l) : ((linkK cf X st).fn0 none b).keys1 l = some ((range cf.tb.cap).map (cd1 (setup cf X) s · |>.k)) := by
    refine Option.filter_eq_some_iff.2 ⟨mapM_some fun i u => ?_, decide_eq_true (pairwise_map.2 (nodup_range.imp_of_mem fun u v n =>
      ⟨fun e => n (far (mem_range.1 u) (mem_range.1 v) (.inl e)), fun e => n (far (mem_range.1 u) (mem_range.1 v) (.inr e))⟩))⟩
    · have pm := (subperm_of_subset h.2.1 (l₂ := range cf.tb.cap) (forall_mem_map.2 fun d v => mem_range.2 (h.1 d v).2)).perm_of_length_le (by rw [length_map, length_range]; exact Nat.le_of_eq h.2.2.symm)
      obtain ⟨d, v, e⟩ := mem_map.1 (pm.symm.subset u); obtain ⟨j, lj, rfl⟩ := gave1 O dq m (h.1 d v).1 (h.1 d v).2; cases (acct1 O lj b).symm.trans e
      obtain ⟨d, f⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := fun x : Cd => x.c.single && x.c.label == cf.d.o.num i) |>.2 ⟨_, v, Bool.and_eq_true_iff.2 ⟨rfl, beq_self_eq_true _⟩⟩); have w := mem_of_find?_eq_some f; have f1 := find?_some f
      obtain ⟨j, l', rfl⟩ := gave1 O dq m (h.1 d w).1 (h.1 d w).2; cases O.pre.num j i (by omega) (by omega) (eq_of_beq (Bool.and_eq_true_iff.1 f1).2); exact congrArg (Option.map _) f
  refine ⟨_, A l h, A, fun d v => ?_⟩; obtain ⟨i, li, rfl⟩ := gave1 O dq m (h.1 d v).1 (h.1 d v).2; rw [acct1 O li b]; intro _ j; rw [← (okAcct O li).2]
  refine ⟨i + 16 * (j % 16), congrArg (Option.map _) (findIdx?_eq_some_iff_getElem.2 ⟨by simpa using li, by rw [getElem_map, getElem_range]; exact beq_self_eq_true _, fun n u e => ?_⟩), fun n tip co => ?_⟩
  · rw [getElem_map, getElem_range] at e; have := far (Nat.lt_trans u li) li (.inl (eq_of_beq e)); omega
  obtain ⟨z, e⟩ : ∃ z, addr cf ((range cf.tb.cap).map (cd1 (setup cf X) s · |>.k)) n tip (i + 16 * (j % 16)) co = some (i, z) := by
    rw [addr, show (i + 16 * (j % 16)) % 16 = i by omega, getElem?_eq_getElem (by simpa using li)]; exact ⟨_, rfl⟩
  obtain ⟨m1, m2, m3⟩ := made1 O (s := s) (rw' n) li; have S := shw_ans (st := st) (g := none) m e (rw' n) m1 m2 m3 fun _ => ⟨1, _, (if_neg (by rw [Card.ok, m2, sd]; simp)).trans (if_pos rfl)⟩
  rw [(O.same (rw' n)).1] at S; exact ⟨z, e, fun _ => S, forall_mem_singleton.2 (.head _)⟩
omit g sb s1
theorem lawQ1_gives (tg : ∀ t h r, Safe.Tg ((F.N t).aC h r)) : Gives (fun G Y => .join [callsK (specK off) F G Y, oneC cf X G]) fun G U => ConsentProgram.LawQk (linkK cf X st) U G :=
  ⟨fun G Y => .join (forall_mem_cons.2 ⟨calls_wf tg, forall_mem_singleton.2 (.join (forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 fun _ _ => ⟨nofun, nofun, nofun, forall_mem_singleton.2 rfl⟩))⟩), fun G ms a _ s g =>
    ⟨⟨Nat.lt_of_lt_of_eq (by decide : 0 < 8) O.ok.tab.2.2.2.2.symm, rfl⟩, fun {_ q _ _ _ _} h e => by
        obtain ⟨_, q⟩ := q; cases q <;> try rfl
        all_goals replace h := Option.map_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := h; cases h; rcases e with ⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩,
      fun {p i} l _ => let ⟨y, u, v⟩ := dOne_eq O dq (g := none) (s := (G.seeds[p]?).getD .z) l; ⟨_, cd1 (setup cf X) ((G.seeds[p]?).getD .z) i, [], fun _ m _ => ⟨y, by rw [Option.mem_def.1 m] at u ⊢; exact congrArg (Option.map _) u, v⟩, acct1 O l⟩,
      fun m _ _ => law_keys1 O dq off rw' g (s.of_join (.head _)) (s.of_join (.tail _ (.head _))) m, fun _ ⟨_, _, z, _⟩ => by cases z <;> rfl⟩⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawQ1_gives
