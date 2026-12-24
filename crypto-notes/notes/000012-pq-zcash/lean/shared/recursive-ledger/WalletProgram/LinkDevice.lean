import WalletProgram.DeviceLinkLaw
import WalletProgram.DeviceTies
import WalletProgram.ProgramOnNet
import WalletProgram.AddressStrings
/-! linkK's device is SingleDevice.device (DSpec, so the device laws for such programs hold of it); LawK. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
attribute [local irreducible] FixedLane.prim TransparentLane.laneMsg Codec.toLE
variable (cf : Conf) (X : Xt) (st : Bool)
def shA (x : Cd) (h : Sh) : SingleDevice.Ask := match h.kind with | 0 => .shw x.c x.en h.j | 2 => .shwM x.c x.en h.j | _ => .shwL x.c x.en (ltx x.c.t.toNat x.k.zk) h.j
def askK (q : (linkK cf X st).prog.Req) (co : W) : U × SingleDevice.Ask := let c := cf.for q.1 0; match q.2 with
  | .one i => (br0 c, .one i) | .leaf => (br0 c, .leaf c.label (ltx c.t (.replicate c.n 0)).less) | .share r => (br0 c, .share (r.r c)) | .enrol r => (br0 c, .join (r.r c) (r.tx c))
  | .shw d h => (h.br, shA d h) | .press _ x => (x.ask c co).getD (0, .one 0)
def occK (s : W) (q : (linkK cf X st).prog.Req) := occ (cf.for q.1 0) (sdK cf X s) (match q.2 with | .press _ x => x.x | _ => [])
variable {cf X st} {F} (O : DOk (S := setup cf X) F) (dq : cf.dq = X.b0.d) (off : ∀ k, cf.d.P.off k = false)
theorem len16 (w : W) : ((enc w).toList.take 16).length = 16 := by
  have f b i r : (ByteArray.toList.loop b i r).length = r.length + (b.size - i) := by fun_induction ByteArray.toList.loop b i r <;> simp_all <;> omega
  simp [ByteArray.toList, f, enc, Cod.put, putW, put64]
theorem dvK {g s br a x y} (h : dev (cf.for g 0) (sdK cf X s) br a x = some y) : dv (setup cf X) (occ (cf.for g 0) (sdK cf X s) x) s (br, a) = some y :=
  dev_inv h
theorem mac_card {S : Setup} {c : Card W} (n : c.n < 256) (p : c.place < 256) (s) : OnceLinks.mac S s (cardW c) = c.tag S.o S.b0.d (sd S s) := by
  rw [cardW, OnceLinks.mac, W4.toNat_ofNat (by omega), W4.toNat_ofNat (by omega), show (W4.ofNat c.single.toNat != .z) = c.single by cases c.single <;> decide]
theorem many_ro {S : Setup} (g) (r : Ro) : many S (r.r (cf.for g 0), if r.zk.isEmpty then none else r.tx (cf.for g 0)) = many S (r.r (cf.for g 0), r.tx (cf.for g 0)) := by
  split <;> simp [many, Ro.r, *]
theorem ask_inv {c : Conf} {x : Rq} {co a} (h : x.ask c co = some a) : a.2.card = some (x.c, x.en) ∧ a.2.lq = x.sec.map (fun z => ⟨x.y, z, [], ltx x.c.t.toNat x.zk, secLeaves z, (enc co).toList.take 16⟩) ∧
    ((∃ ys q l, x.q = some q ∧ a.2 = .press x.c x.en ys q l) ∨ ∃ l, x.q = none ∧ a.2 = .lane x.c x.en l) ∧ ∀ co', x.ask c co' = some (a.1, a.2.rnd ((enc co').toList.take 16)) := by
  simp only [Rq.ask] at h ⊢; generalize x.q = q at h ⊢; cases q <;> obtain ⟨l, u, rfl⟩ := Option.map_eq_some_iff.1 h
  · obtain ⟨v, w⟩ := Option.filter_eq_some_iff.1 u; refine ⟨rfl, v.symm, .inr ⟨_, rfl, rfl⟩, fun _ => ?_⟩; obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 v; simp only [e, Option.map_some, Option.filter_some]; rw [ite_eq_left w]; rfl
  · exact ⟨rfl, rfl, .inl ⟨_, _, _, rfl, rfl⟩, fun _ => by simp only [u, Option.map_some, SingleDevice.Ask.rnd, Option.map_map]; rfl⟩
include O dq in
theorem dqs (g) : ∀ b ∈ (cf.for g 0).tb.rows, b.d = (cf.for g 0).dq := fun b m => by
  have v := O.ok.tab.1; simp only [Table.ok, Bool.and_eq_true, all_eq_true, beq_iff_eq] at v; exact (v.2.1.1.1.1 b m _ O.b0).1.1.1.1.1.2.trans dq.symm
include off in
theorem tx_eq {c : Conf} {x : Rq} {co a} (h : x.ask c co = some a) : txK (setup cf X) a.2 = (txOf cf x.q x.sec, (x.q.map (toInt ·.hd.vbal)).getD 0) := by
  obtain ⟨-, l, ⟨_, q, _, e, u⟩ | ⟨_, e, u⟩, -⟩ := ask_inv h <;> rw [u] at l ⊢ <;> rw [e]
  · simp only [txK, txOf, Hd.m, ChainCircuits.u, ChainCircuits.uN, X.b0.on, parOf, off]; rfl
  · obtain ⟨z, v, rfl⟩ := Option.map_eq_some_iff.1 l.symm; rw [v]; rfl
def specK (off : ∀ k, cf.d.P.off k = false) : DSpec (S := setup cf X) (linkK cf X st).prog where
  ask := askK cf X st
  occ := occK cf X st
  dev {s q co pg y} h := by
    obtain ⟨g, q⟩ := q; cases q <;> replace h := Option.map_eq_some_iff.1 h <;> obtain ⟨⟨u, v⟩, d, e⟩ := h <;> cases e
    case shw x z => obtain ⟨⟨u, r⟩, d, e⟩ := Option.map_eq_some_iff.1 d
                    refine ⟨r, (dvK d).trans (by cases r <;> cases e <;> rfl), ?_, nofun, ?_, ?_, ?_, nofun⟩ <;> simp only [askK, shA] <;> split <;> first | (rintro _ ⟨⟩ <;> first | rfl | exact fun n p => ⟨_, .head _, mac_card n p⟩) | (rintro _ _ ⟨⟩)
    case press i x =>
      simp only [dPress, Option.bind_eq_some_iff] at d; obtain ⟨⟨z, r⟩, ⟨a, h, d⟩, c⟩ := d; cases r <;> cases c; have t := tx_eq (X := X) off h; obtain ⟨c, l, k, -⟩ := ask_inv h; replace d := dvK d
      simp only [askK, h, Option.getD_some]; refine ⟨_, d, fun _ m n p => by cases c.symm.trans m; exact ⟨_, .head _, mac_card n p⟩, nofun, fun _ _ e => (by rw [e] at c; cases c), fun z m => ?_, fun _ m => ?_, fun e m => ⟨_, _, rfl, by rw [t]; rfl, ?_⟩⟩
      · rcases k with ⟨_, _, _, -, k⟩ | ⟨_, -, k⟩ <;> rw [k] at l m ⊢ <;> simp only [zOf, Option.mem_def, Option.bind_eq_some_iff] at m <;> obtain ⟨_, u, v⟩ := m <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (l.symm.trans u) <;> cases v <;> rfl
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (l.symm.trans m); rfl
      · simp only [sigsK, sgOf, map_map, mem_append, mem_map, mem_flatMap, Option.mem_toList, Option.bind_eq_some_iff] at m; refine m.imp ?_ ?_ <;> clear m
        · rintro ⟨e, m, rfl⟩; obtain ⟨_, u, -, v, -⟩ := sigs_inv d; cases c.symm.trans u; obtain ⟨_, _, _, _, -, _, -, _, -, -, -, rfl⟩ := v e m; exact m
        · rintro ⟨_, ⟨e, m, rfl⟩, w, ⟨z, u, v⟩, rfl⟩; rw [t, l]; exact ⟨e, m, _, congrArg (Option.map _) u, w, v, rfl⟩
    all_goals replace d := Option.bind_eq_some_iff.1 d; obtain ⟨⟨z, r⟩, d, e⟩ := d; replace d := dvK d
    case leaf | share => cases r <;> cases e; exact ⟨_, d, nofun, nofun, nofun, nofun, nofun, nofun⟩
    all_goals cases r <;> try cases e
    all_goals rw [mkCd] at e; split at e <;> cases e; refine ⟨_, d, nofun, fun _ m => by cases mem_singleton.1 m; exact ⟨_, rfl⟩, ?_, ?_, nofun, nofun⟩
    exact nofun; exact nofun; rintro _ _ ⟨⟩; exact congrArg some (many_ro ..); rintro _ ⟨⟩; exact congrArg (TransparentLane.Text.mk 1 · 0 0 _) (by simp [tOf, askK, Ro.r])
/-- Dv -/
theorem drew_pay {s q co pg y z r} (h : (linkK cf X st).prog.dev s q co = some (pg, y)) (e : OnceLinks.read (setup cf X) pg = some (.pay z r)) (off : ∀ k, cf.d.P.off k = false) :
    ∃ ans, dv (setup cf X) (fun _ _ _ => true) s (askK cf X st q co) = some (pg.1, ans) ∧ (linkK cf X st).prog.about q = (txK (setup cf X) (askK cf X st q co).2).1 := by
  obtain ⟨a, d, -⟩ := (specK off).dev h; refine ⟨a, SingleDevice.dev_occ d, ?_⟩; have k := (read_inv e).1; obtain ⟨_, -, v⟩ := SingleDevice.inv d; obtain ⟨_, c⟩ := SingleDevice.kind_card d (by omega); obtain ⟨g, q⟩ := q; cases q <;> try cases c
  · simp only [specK, askK, shA] at v; split at v <;> first | (obtain ⟨-, _, -, _, -, v⟩ := v; cases v) | (obtain ⟨-, -, v⟩ := v; rw [(Prod.mk.inj v).1] at k; simp at k) | skip
    all_goals first | (obtain ⟨-, _, -, _, -, v⟩ := v; rw [(Prod.mk.inj v).1] at k; simp at k) | (obtain ⟨-, -, _, -, _, -, v⟩ := v; rw [(Prod.mk.inj v).1] at k; simp at k)
  · simp only [specK, askK] at c ⊢; cases u : Rq.ask .. <;> rw [u] at c; cases c; rw [Option.getD_some, tx_eq off u]; rfl
theorem press_free {c s x co y} (d : dPress c s x co = some y) (co') : ∃ r, dPress c s x co' = some (y.1, r) := by
  simp only [dPress, Option.bind_eq_some_iff] at d ⊢; obtain ⟨⟨z, r⟩, ⟨a, h, d⟩, v⟩ := d; cases r <;> cases v
  obtain ⟨e, f⟩ := Option.filter_eq_some_iff.1 d; obtain ⟨l, u⟩ := SingleDevice.dev_rnd (len16 co') e; exact ⟨_, (z, .sigs _ l), ⟨_, (ask_inv h).2.2.2 co', Option.filter_eq_some_iff.2 ⟨u, f⟩⟩, rfl⟩
theorem key_ro (g b) (r : Ro) : (r.ak (cf.for g b)).key = many (setup cf X) (r.r (cf.for g 0), r.tx (cf.for g 0)) ∨ cf.dq ≠ X.b0.d := by
  refine Decidable.or_iff_not_imp_right.2 fun e => ?_; rw [many, show (setup cf X).b0.d = cf.dq from (Decidable.not_not.1 e).symm, AK.key]
  refine congr (congrArg _ (by simp [Ro.ak, Ro.r, Conf.for])) ?_; rw [Option.filter_some]; change (if (r.lk (cf.for g 0)).isEmpty then none else some (ltx _ (r.lk (cf.for g 0)))) = _; unfold Ro.lk
  by_cases z : (r.r (cf.for g 0)).lz = .z; simp [z]
  have n : r.zk.isEmpty = false := Bool.eq_false_iff.2 fun n => z (ite_eq_left n)
  rw [ite_eq_right z, n, ite_eq_left (Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 z, beq_iff_eq.2 (by rw [Ro.r, n]; rfl)⟩)]; rfl
variable {G : HushGames.Env (netW cf X)} {U : Univ (linkK cf X st).prog}
include dq in
theorem lawK_many (g : HushGames.Cfg (netW cf X)) (r) : (readK cf X st).ks (((linkK cf X st).fn g).keysR r) = [many (setup cf X) ((linkK cf X st).ro g.grp r)] :=
  congrArg ([·]) (((key_ro ..).resolve_right (· dq)).trans (many_ro ..).symm)
theorem lawK_free {p q s y sd co} (h : Drew0 U G p q s y) (m : G.seeds[p]? = some sd) : ((linkK cf X st).dev sd q co).bind (OnceLinks.read (setup cf X) ·.1) = some s := by
  obtain ⟨-, _, m', c, pg, -, d, e⟩ := h; cases m.symm.trans m'; obtain ⟨g, q⟩ := q; cases q
  case press => replace d := Option.map_eq_some_iff.1 d; obtain ⟨_, d, u⟩ := d; obtain ⟨r, d⟩ := press_free d co; cases u; exact Option.bind_eq_some_iff.2 ⟨_, Option.map_eq_some_iff.2 ⟨_, d, rfl⟩, e⟩
  all_goals exact Option.bind_eq_some_iff.2 ⟨_, d, e⟩
include O dq
/-- a card in a reply: account i of the seed, or the roster's -/
theorem card_of {p q s d y} (h : Drew0 U G p q s (.card d, y)) : ∃ w ∈ G.seeds[p]?, Own (cf.for q.1 0) (sdK cf X w) d ∧ ((∃ i < cf.tb.cap, d.c.single = true ∧ d.c.label = cf.d.o.num i ∧ d.k.key = OnceLinks.one (setup cf X) w i) ∨
    ∃ r, q.2 = .enrol r ∧ d.c.single = false ∧ d.k = r.ak (cf.for q.1 0) ∧ s = .enrol d.c.label d.k.au d.c.t.toNat d.c.n) := by
  obtain ⟨-, w, m, c, pg, -, h, e⟩ := h; obtain ⟨g, q⟩ := q; have z l : ∀ k ∈ (TransparentLane.single FixedLane.prim (sdK cf X w).sn l).keys, (W4.ofNat k).toNat = k := forall_mem_singleton.2 (W4.toNat_ofNat (O.pk ..))
  cases q <;> replace h := Option.map_eq_some_iff.1 h <;> obtain ⟨⟨u, v⟩, h, k⟩ := h <;> cases k <;> obtain ⟨⟨a, r⟩, f, j⟩ := Option.bind_eq_some_iff.1 h <;> obtain ⟨rfl, k⟩ := mkCd_inv (dqs O dq g) j <;>
    obtain ⟨b, mb, i⟩ := SingleDevice.inv (dvK f) <;> obtain ⟨e1, e2⟩ := O.same mb
  · obtain ⟨l, -, i⟩ := i; rw [e1, e2] at i; have i := (Prod.mk.inj (SingleDevice.Ans.card.inj (Prod.mk.inj i).2)).1
    refine ⟨w, m, enrol_own (y := ⟨[], [], [], []⟩) (dqs O dq g) (z _) (.inr h), .inl ⟨_, l, by rw [i]; rfl, by rw [i]; rfl, ?_⟩⟩
    rw [← (okAcct O l).2, k, map_congr_left (z _), map_id', i, show (cf.for g 0).dq = _ from dq]; rfl
  · have o := enrol_own (i := 0) (s := sdK cf X w) (dqs O dq g) (z _) (.inl h); obtain ⟨-, c1, c2⟩ := enrol_card (dqs O dq g) h; refine ⟨w, m, o, .inr ⟨_, rfl, by rw [c1]; rfl, c2, ?_⟩⟩
    obtain ⟨-, -, i⟩ := i; obtain ⟨i, n⟩ := Prod.mk.inj i; rw [← (Prod.mk.inj (SingleDevice.Ans.card.inj n)).1, e1] at i; rw [mkCd] at j; split at j; swap; cases j; cases (Prod.mk.inj (Option.some.inj j)).1
    replace e := read_inv e; rw [o.au, show (cf.for g 0).dq = _ from dq]; cases s <;> simp [OnceLinks.Rd, i, banner] at e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl
theorem lawK_one {b p w l k} (m : G.seeds[p]? = some w) (h : ∀ d ∈ l, ∃ q s g, Drew U G p q s (.card d, g)) (e : ((linkK cf X st).fn0 none b).keys1 l = some k) :
    (readK cf X st).ks k = (range cf.tb.cap).map (OnceLinks.one (setup cf X) w) := by
  obtain ⟨n, f⟩ := keys1_spec e; refine ext_getElem? fun i => ?_; change (k.map AK.key)[i]? = _; have c : cf.tb.cap = 8 := O.ok.tab.2.2.2.2
  by_cases u : i < cf.tb.cap; swap; rw [getElem?_eq_none (by simp [n]; exact Nat.le_of_not_lt u), getElem?_eq_none (by simp; omega)]
  obtain ⟨d, md, s, l, e⟩ := f i u; obtain ⟨_, _, _, v⟩ := h d md; obtain ⟨_, m', -, ⟨j, a, -, t, z⟩ | ⟨_, -, t, -⟩⟩ := card_of O dq v.1; swap; cases s.symm.trans t
  cases m.symm.trans m'; cases O.pre.num _ _ (by omega) (by omega) (l.symm.trans t); simp [e, z, u]
theorem lawK_fit {g : HushGames.Cfg (netW cf X)} {l t n r d p q s y} (e : g.grp = some (l, t, n)) (f : ((linkK cf X st).fn g).fit r d = true) (h : Drew U G p q s (.card d, y)) :
    let k := many (setup cf X) ((linkK cf X st).ro g.grp r); s = .enrol l k.au t n ∧ ((linkK cf X st).prog.ros q).map (many (setup cf X)) = some k := by
  obtain ⟨a, -, _, -, c, u, v⟩ := fit_spec f; have k := lawK_many (st := st) dq g r; rw [show ConsentProgram.Fn.keysR _ r = _ from a] at k; rw [← (cons.inj k).1]
  obtain ⟨_, -, -, ⟨_, -, z, -⟩ | ⟨r', i, -, j, rfl⟩⟩ := card_of O dq h.1; rw [c] at z; cases z
  obtain ⟨g', q⟩ := q; cases i; refine ⟨?_, congrArg some ((many_ro ..).trans (((key_ro ..).resolve_right (· dq)).symm.trans (by rw [j])))⟩
  rw [c]; simp only [Ro.card, Ro.r, u, UInt64.toNat_ofNat', Nat.mod_eq_of_lt v]; rw [e]; rfl
omit dq in include off in
theorem lawK_kind {p g x s y} (h : Drew U G p (g, x) s y) : match (generalizing := false) x, s with
    | .one i, .one j a => i = j ∧ ∀ sd ∈ G.seeds[p]?, a = (OnceLinks.one (setup cf X) sd i).au | .leaf, .part _ | .share _, .part _ | .enrol _, .enrol .. | .enrol _, .view _ | .shw .., .addr .. | .press .., .pay .. => True | _, _ => False := by
  obtain ⟨-, w, m, c, pg, -, d, e⟩ := h.1; obtain ⟨r, v, -⟩ := (specK off).dev d; obtain ⟨b, mb, i⟩ := SingleDevice.inv v; replace e := read_inv e; clear h
  have k : match (generalizing := false) x with | .one _ => pg.1.kind = 8 | .leaf | .share _ => pg.1.kind = 6 ∨ pg.1.kind = 7 | .enrol _ => pg.1.kind = 9 | .shw .. => 1 < pg.1.kind ∧ pg.1.kind < 5 | .press .. => pg.1.kind < 2 := by
    cases x; exact congrArg (·.1.kind) i.2.2; exact .inl i.1; exact .inr i.1; exact congrArg (·.1.kind) i.2.2
    · simp only [specK, askK, shA] at i; split at i; obtain ⟨-, _, -, _, -, i⟩ := i; rotate_left; obtain ⟨-, -, i⟩ := i; rotate_left; obtain ⟨-, -, _, -, _, -, i⟩ := i; all_goals rw [(Prod.mk.inj i).1]; simp
    · replace d := Option.map_eq_some_iff.1 d; obtain ⟨_, d, u⟩ := d; simp only [dPress, Option.bind_eq_some_iff] at d; obtain ⟨⟨z, r⟩, ⟨a, h, d⟩, v⟩ := d; cases r <;> cases v; cases u; exact (sigs_inv (dvK d)).choose_spec.2.1
  cases x <;> cases s <;> simp only [OnceLinks.Rd] at e k ⊢ <;> try (first | omega | (obtain ⟨_, _, _, -, e⟩ := e; omega))
  obtain ⟨l, u, i⟩ := i; obtain ⟨-, _, e, rfl⟩ := e; rw [(Prod.mk.inj i).1, (O.same mb).1, (O.same mb).2] at e; cases e
  exact ⟨by rw [SingleDevice.card1, O.num _ (by omega), W4.toNat_ofNat (by omega)], fun _ z => by cases m.symm.trans z; rw [← (okAcct O l).2]; rfl⟩
/-! Addresses. -/
variable (cf X st) in
def strF (off : ∀ k, cf.d.P.off k = false) (G : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X st).prog) : Cs := .join ((asks (specK off) G Y).map fun
  | (s, .shw k _ j) => strC (setup cf X) (k.avk cf.d.o X.b0.d (sd (setup cf X) s)) (k.view cf.d.o (sd (setup cf X) s)) j | _ => {})
omit O dq in
theorem strF_wf (G Y) : (strF cf X st off G Y).Wf (setup cf X) := .join (forall_mem_map.2 fun _ _ => by split; exact strC_wf; exact ⟨nofun, nofun, nofun, nofun⟩)
omit O dq in
theorem own_lane {S : Setup} {k : Key} {t j} (z : k.z = some t) (l : j < 2 ^ 96) : let s := [0, j, ((TransparentLane.view S.net S.o t k.vr).addr S.net j 1).w].map W4.ofNat; owns S k s = true ∧ ∀ n, cur S n s = true := by
  simp [owns, cur, OnceLinks.outOf, Key.coin, z, TransparentLane.View.own, TransparentLane.View.addr, W4.toNat_ofNat (show j < 2 ^ 256 by omega), W4.toNat_ofNat Safe.hN_lt, show (W4.ofNat 0).toNat = 0 from rfl, l, -Nat.reducePow]
omit O dq in
theorem own_mint {S : Setup} {k : Key} {j} {b : Branch W} (l : j / 2 ^ 96 = 1) : let n := (S.T.m.mint S.o b.par k.au k.vr (j, 0, .z, 0)).nt; let s := [j / 2 ^ 96, j % 2 ^ 96, (kOf (val S.o) n.rcm n.pk).toNat].map W4.ofNat
    owns S k s = true ∧ ∀ n, cur S n s = true := by
  have e (x : PK W) : x.pk S.o b.par = x.pk S.o S.b0.par := by simp only [PK.pk, ChainCircuits.u, b.on, S.b0.on]
  simp [owns, cur, OnceLinks.outOf, Key.mint, PS.minted, PS.mint, Option.filter, l, e, W4.toNat_ofNat (show j % 2 ^ 96 < 2 ^ 256 by omega), W4.ofNat_toNat, show (W4.ofNat 1).toNat = 1 from rfl, show j % 2 ^ 96 + 2 ^ 96 = j by omega, Nat.mod_lt, -Nat.reducePow]
variable {Y a} (I : U.In Y) (g : Good (setup cf X) a) (sb : (callsK (specK off) F G Y).Sub a) (ss : (strF cf X st off G Y).Sub a) (la : DevicePress.Lawful cf.d.o cf.tb) (ek : ∀ V ∈ DefaultFormat.all cf.tb.tab, EkLen (setup cf X) V)
include I g sb ss la ek
omit dq
theorem shown {p c d h s y} (u : Drew U G p (c, .shw d h) s y) : ∃ x ∈ acs (specK off) G Y, x.Ok (setup cf X) ∧ G.seeds[p]? = some x.s ∧ d.c.avk cf.d.o X.b0.d (sd (setup cf X) x.s) = (x.key (setup cf X)).au ∧ ∃ f z l, s = .addr (x.key (setup cf X)).au f z l ∧
    fpOf (setup cf X) z = f ∧ owns (setup cf X) (x.key (setup cf X)) z = true ∧ ∀ n, cf.tb.at? h.br = some (OnceLinks.br (setup cf X) n) → cur (setup cf X) n z = true := by
  have k := lawK_kind O off u; obtain ⟨r, w, m, co, pg, wc, v, e⟩ := u.1; replace e := read_inv e; cases s <;> try exact k.elim
  obtain ⟨x, mx, o, rfl, -, k2, k3, -, tx⟩ := card_tie O I g sb u m wc v (k := (d.c, d.en)) (by simp only [specK, askK, shA]; split <;> rfl)
  have A := ss.of_join (mem_map_of_mem (mem_flatMap.2 ⟨_, I.rq r, mem_flatMap.2 ⟨_, Option.mem_toList.2 m, mem_map_of_mem (I.word wc)⟩⟩))
  replace v := Option.map_eq_some_iff.1 v; obtain ⟨_, v, j⟩ := v; cases j; replace v := Option.map_eq_some_iff.1 v; obtain ⟨z, v, j⟩ := v; obtain ⟨b, mb, i⟩ := SingleDevice.inv (dvK v); have q := (O.same mb).1
  refine ⟨x, mx, o, m, k3, ?_⟩; obtain ⟨_, _, _, -, e⟩ := e; simp only [specK, askK, shA] at A tx; clear v; generalize h.kind = n at i A tx
  match n with
  | 0 => obtain ⟨-, V, mv, r, f, rfl⟩ := i; cases j; replace e := e.resolve_right (nomatch ·.1); obtain ⟨-, e, rfl⟩ := e; cases e; rw [q] at f ⊢
         obtain ⟨s1, s2, s3⟩ := str_k la (at_mem mb) mv (ek _ (DefaultFormat.row_all (mem_of_find?_eq_some mv))) g A; rw [show V.1.adr .. = r by rw [f]; cases V.1 <;> rfl] at s1 s2 s3
         have t : putV (cf.for c 0) h (fun _ _ => r) = V.1.s.putA cf.d.o r := by rw [putV, show (cf.for c 0).tb.at? h.br = _ from mb, Option.bind_some, show DefaultFormat.ver b.par (cf.for c 0).tb.tab h.j = _ from mv]; rfl
         exact ⟨_, _, _, by rw [← k3]; rfl, t ▸ s1, t ▸ s2 _ k3.symm k2.symm, fun n e => by cases mb.symm.trans e; rw [cur, t, s3]; exact Bool.or_true _⟩
  | 2 => obtain ⟨-, l, rfl⟩ := i; cases j; replace e := e.resolve_left (nomatch ·.1); obtain ⟨e, rfl, f⟩ := e; cases e; obtain ⟨-, rfl⟩ := f.resolve_right (nomatch ·.1); rw [q]
         have := own_mint (S := setup cf X) (k := x.key (setup cf X)) (b := b) l; rw [← k3, show (x.key (setup cf X)).vr = _ from k2.symm] at this; exact ⟨_, _, _, by rw [← k3]; rfl, rfl, this.1, fun n _ => this.2 n⟩
  | 1 | _ + 3 => obtain ⟨-, l, t, mt, r, f, rfl⟩ := i; cases j; replace e := e.resolve_left (nomatch ·.1); obtain ⟨e, rfl, f'⟩ := e; cases e; obtain ⟨-, rfl⟩ := f'.resolve_left (nomatch ·.1); obtain ⟨rfl, nz⟩ := tx _ rfl _ _ _ mt
                 have := own_lane (S := setup cf X) (k := x.key (setup cf X)) (ite_eq_right nz) l; rw [show (x.key (setup cf X)).vr = _ from k2.symm, sd, ← f] at this; exact ⟨_, _, _, by rw [← k3, q]; rfl, rfl, this.1, fun n _ => this.2 n⟩
theorem lawK_addr {p q v f s l y k} (u : Drew U G p q (.addr v f s l) y) (h : Hon U G k) (e : k.au = v) : fpOf (setup cf X) s = f ∧ owns (setup cf X) k s = true := by
  obtain ⟨c, q⟩ := q; have i := lawK_kind O off u; cases q <;> try exact i.elim
  obtain ⟨x, m, o, -, -, _, _, _, j, r, t, -⟩ := shown O off I g sb ss la ek u; cases j; obtain ⟨z, n, w, rfl, -⟩ := hon_ac (V := specK off) O I h
  rw [(key_eq g O.pre (acS sb n) (acS sb m) w o e).1]; exact ⟨r, t⟩
include dq in
/-- shw, with the card's keys at the host's place i, at most 16 accounts, and the dial's row -/
theorem lawK_shw {c k v j x l tip co i z d p s y} (rw' : cf.tb.at? (cf.d.sel (cf.d.hi l)).P.branch = some (OnceLinks.br (setup cf X) l)) (n : k.length ≤ 16) (kd : i < k.length → k[i]? = some d.k) (h : (linkK cf X st).choice k v j = some x)
    (e : addr cf k l tip x co = some (i, z)) (b : ∃ q s y, Drew U G p q s (.card d, y)) (u : Drew U G p (c, .shw d z) s y) : ∃ e f n, s = .addr v e f n ∧ cur (setup cf X) l f = true := by
  obtain ⟨t, -, -, m, r, _, _, _, rfl, -, -, w⟩ := shown O off I g sb ss la ek u; obtain ⟨_, _, _, b⟩ := b; obtain ⟨_, m', o, -⟩ := card_of O dq b.1; cases m.symm.trans m'
  replace h := Option.map_eq_some_iff.1 h; obtain ⟨f, h, rfl⟩ := h; obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e; obtain ⟨e1, e2⟩ := Prod.mk.inj e; obtain ⟨h1, h2, -⟩ := findIdx?_eq_some_iff_getElem.1 h
  rw [show i = f by omega, getElem?_eq_getElem h1] at kd; replace kd := kd h1; refine ⟨_, _, _, by rw [← r, ← beq_iff_eq.1 h2, Option.some.inj kd, o.au, ← dq]; rfl, w _ (by rw [← e2]; split <;> exact rw')⟩
omit I g sb ss la ek in
/-- the card clause: the card's keys stand at its place -/
theorem card_at {c : HushGames.Cfg (netW cf X)} {k d} (h : (∃ R, ((linkK cf X st).fn c).fit R d = true ∧ k = ((linkK cf X st).fn c).keysR R) ∨ ∃ l, ((linkK cf X st).fn c).keys1 l = some k ∧ ∀ e ∈ l, ((linkK cf X st).fn c).cdAcct e = ((linkK cf X st).fn c).cdAcct d → e = d) :
    k.length ≤ 16 ∧ let i := ((linkK cf X st).fn c).cdAcct d; i < k.length → k[i]? = some d.k := by
  rcases h with ⟨R, f, rfl⟩ | ⟨l, e, u⟩
  · rw [show ConsentProgram.Fn.keysR _ R = _ from (fit_spec f).1]; exact ⟨Nat.le_add_left 1 15, fun z => by rw [Nat.lt_one_iff.1 z]; rfl⟩
  · obtain ⟨n, f⟩ := keys1_spec e; have c8 : cf.tb.cap = 8 := O.ok.tab.2.2.2.2; replace n : k.length = cf.tb.cap := n
    refine ⟨by omega, fun z => ?_⟩; obtain ⟨x, m, s, t, v⟩ := f _ (n ▸ z); refine u x m ?_ ▸ v; generalize ConsentProgram.Fn.cdAcct _ d = i at z t
    change (if _ && !x.c.single then 999 else cdAcct x) = i; rw [cdAcct, s, t, show (cf.for c.grp c.born).d.o.num i = _ from O.num i (by omega), W4.toNat_ofNat (by omega)]; simp
omit I g sb ss in include dq in
/-- LawK on the program's link -/
theorem lawK_gives (tg : ∀ t h r, Safe.Tg ((F.N t).aC h r)) (rw' : ∀ l, cf.tb.at? (cf.d.sel (cf.d.hi l)).P.branch = some (OnceLinks.br (setup cf X) l)) :
    Gives (fun G Y => .join [callsK (specK off) F G Y, strF cf X st off G Y]) fun G U => ConsentProgram.LawK (linkK cf X st) (readK cf X st) U G :=
  ⟨fun G Y => .join (by simp [calls_wf tg, strF_wf]), fun G ms a _ s g => have i := of_in G ms; have sb := s.of_join (.head _); have ss := s.of_join (.tail _ (.head _))
    { one := fun m h e _ => lawK_one O dq m h e, many := fun g r _ => lawK_many dq g r, fit := fun e f h _ => .inl (lawK_fit O dq e f h), free := lawK_free
      kind := fun {_ _ x s _} h => by have := lawK_kind O off h; cases x <;> cases s <;> exact this
      addr := lawK_addr O off i g sb ss la ek, shw := fun _ h e c b z u => lawK_shw O dq off i g sb ss la ek (rw' _) (card_at O z).1 (c ▸ (card_at O z).2) h e b u }⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawK_gives
#print axioms WalletNet.PlanLaws.lawK_addr
#print axioms WalletNet.PlanLaws.lawK_shw
#print axioms WalletNet.PlanLaws.lawK_many
#print axioms WalletNet.PlanLaws.lawK_free
#print axioms WalletNet.PlanLaws.lawK_one
#print axioms WalletNet.PlanLaws.lawK_fit
#print axioms WalletNet.PlanLaws.lawK_kind
#print axioms WalletNet.PlanLaws.specK
#print axioms WalletNet.PlanLaws.drew_pay
