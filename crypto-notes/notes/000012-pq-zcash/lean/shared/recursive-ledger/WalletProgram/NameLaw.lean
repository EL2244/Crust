import WalletProgram.PlanFileLaws
import WalletProgram.LinkDevice
import LedgerRules.SigningDeviceActs
/-! LawN (one name, one mined txid) on linkK. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe LedgerRules.ChainCircuits.TransparentLane List
attribute [local irreducible] FixedLane.prim TransparentLane.laneMsg Codec.toLE
variable (cf : Conf) (X : Xt) (st : Bool)
def id0 (x : Rq) : Nat := ((x.sec.map ids).getD []).headD 0
def nts (x : Rq) : List (Note W) := x.q.toList.flatMap (·.acts true)
def plOf (x : Rq) : Pl := ⟨⟨0, .pay, [], [], [], 0, 0, 0, [], false, false, false, 0, 0, .z, .z, 0, 0, 0, .z⟩, x.q.map fun q => ⟨⟨q.hd, [], .z, .z, .z, .z, .z, .z, 0, 0, (q.cells.getLast?.map (·.x1)).getD 0, none⟩, q, .z, .z, [], ⟨.z, .z, .z, 0, 0, false⟩, true⟩, [], x.sec, [], 0, none, 0, 0⟩
def nameC (Y : Lst (linkK cf X st).prog) : Cs := { D := Y.rq.flatMap fun q => match q.2.2 with | .press _ x => SingleDevice.inC cf.d.o (id0 x) (nts x) | _ => [] }
variable {cf X st}
theorem nameC_wf (Y) : (nameC cf X st Y).Wf (setup cf X) := by
  have h : Tg (nameC cf X st Y).D := Tg_flat fun _ => by
    split; exact Tg_app.2 ⟨forall_mem_map.2 fun _ _ => .inr ⟨(by decide : 128 ≤ 212), (by decide : 212 < 256)⟩, Tg_flat fun _ => by unfold Safe.noteC cmC; tg⟩; exact Tg_nil
  exact ⟨fun y m => (h y m).imp_right fun h => ⟨h.1, Nat.lt_trans h.2 (by decide)⟩, nofun, nofun, nofun⟩
theorem read_name {S pg z r} (h : OnceLinks.read S pg = some (.pay z r)) : z.name = pg.1.head ∧ z.name ≠ [] := by
  unfold OnceLinks.read at h; dsimp only at h; split at h <;> (try split at h) <;> (try split at h) <;> (try simp only [Option.map_eq_some_iff] at h) <;> first | (cases h <;> simp_all; done) | (obtain ⟨_, _, ⟨⟩⟩ := h)
theorem dig_ids {s : FixedLane.Sc} (h : (s.dig FixedLane.cz).isSome) : (ids s).headD 0 < 2 ^ 256 := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 h; obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h
  have := all_eq_true.1 (Bool.and_eq_true_iff.1 (Option.ite_none_right_eq_some.1 h).1).1; unfold ids; generalize map _ s.ins = l at this; cases l; exact Nat.two_pow_pos _; exact of_decide_eq_true (this _ (.head _))
/-- what the device tested -/
theorem press_firm {c s x co pg g} (z0 : zero c.d.o = .z) (h : dPress c s x co = some (pg, g)) (n : pg.1.head ≠ []) : pg.1.head = names c.d.o (id0 x) (nts x) ∧
    (∀ q ∈ x.q, (∃ B ∈ c.tb.rows, ∃ b ∈ c.tb.at? q.hd.branch, (sign c.d.o B.par byWord (fun _ _ => true) (x.c.avk c.d.o b.d s.w) q).isSome) ∧ q.fee.isSome ∧ (q.lo = 0 ∧ q.cells.length = q.hd.As.length) ∧ q.hd.lane = (x.sec.map dig).getD .z) ∧
    (∀ z ∈ x.sec, (z.dig FixedLane.cz).isSome ∧ z.exp ≠ 0) ∧ (x.q = none → ∃ z ∈ x.sec, ids z ≠ []) := by
  simp only [dPress, Option.bind_eq_some_iff] at h; obtain ⟨⟨u, r⟩, ⟨⟨br, a⟩, e, d⟩, v⟩ := h; cases r <;> cases v; obtain ⟨-, l, k, -⟩ := ask_inv e; clear e; obtain ⟨b, -, d⟩ := Option.bind_eq_some_iff.1 (dev_inv d)
  have ex {b k en v m w t} {l : SingleDevice.Lq} (h : l.run FixedLane.prim c.d.o c.tb FixedLane.cz s.sn b k en v m w = some t) : l.x.exp ≠ 0 ∧ (m.isSome → l.ks ≠ [] → (l.x.dig FixedLane.cz).isSome) := by
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; replace h := (Option.filter_eq_some_iff.1 h).1
    simp only [devLane, Option.bind_eq_bind, Option.bind_eq_some_iff, DevicePress.gd, Bool.and_eq_true, bne_iff_ne] at h; obtain ⟨-, h, p, i, _, j, -⟩ := h; refine ⟨h.1.1, fun y w => ?_⟩
    obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.1 y; obtain ⟨_, _, w⟩ := exists_cons_of_ne_nil w; simp only [w, mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at i; obtain ⟨_, -, _, -, rfl⟩ := i
    simp only [Option.toList_some, flatMap_singleton, map_cons, mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at j; obtain ⟨_, ⟨_, j, -⟩, -⟩ := j
    unfold laneMsg at j; obtain ⟨_, j, -⟩ := Option.bind_eq_some_iff.1 j; rw [j]; rfl
  dsimp only at k l d; rcases k with ⟨ys, q, lq, eq, rfl⟩ | ⟨lq, eq, rfl⟩ <;> replace l : _ = Option.map _ _ := l <;>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, SingleDevice.Ask.lq] at d l
  · obtain ⟨-, -, r, p, t, ru, rfl, -⟩ := d; obtain ⟨-, -, -, -, -, wh, -⟩ := Table.press_inv p; obtain ⟨b', mb, p⟩ := Option.bind_eq_some_iff.1 p; obtain ⟨B, m, p⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 p).1
    replace m := mem_map.1 (mem_of_find?_eq_some m); obtain ⟨B, m, rfl⟩ := m; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at p; obtain ⟨-, -, y, f, -⟩ := p
    have fe := (DevicePress.whole_shape B.on f wh).1; have pl := pressL_inv _ _ _ _ _ (B.on _) (pressF_whole B.on f wh); have f := pressN_inv _ _ _ _ _ B.on pl.1
    obtain ⟨_, su, -⟩ := f.2.1 (Bool.or_eq_true_iff.2 (.inl fe)); replace f := f.1
    simp only [ChainCircuits.press, Option.bind_eq_bind, Option.bind_eq_some_iff] at f; obtain ⟨-, -, _, -, -, -, o, sg, -⟩ := f
    simp only [FReq.whole, SReq.hi, Bool.and_eq_true, beq_iff_eq] at wh; subst l; simp only [id0, nts, eq, Option.toList_some, flatMap_singleton, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, and_true]
    generalize x.sec = sc at su pl ru ⊢; cases sc <;> have w := (Option.ite_none_right_eq_some.1 su).1 <;> simp only [Bool.and_eq_true, beq_iff_eq] at w
    · exact ⟨by rw [show q.hd.coin = 0 from w.1.2]; rfl, ⟨⟨B, m, b', mb, by rw [show sign .. = _ from sg]; rfl⟩, fe, by omega, w.1.1.trans z0⟩, nofun⟩
    · refine ⟨by rw [show q.hd.coin = _ from w.1.2]; rfl, ⟨⟨B, m, b', mb, by rw [show sign .. = _ from sg]; rfl⟩, fe, by omega, w.1.1⟩, fun z e => ?_⟩; cases e
      simp only [Option.map_some, Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at ru; obtain ⟨_, ⟨_, j, -⟩, -⟩ := ru; refine ⟨?_, (ex j).1⟩
      have := pl.2.1 _ rfl; rename_i z _ _; cases e : z.dig FixedLane.cz; swap; rfl; exact (this (by simp only [TransparentLane.reads, e, z0]; rfl)).elim
  · obtain ⟨t, j, rfl, -⟩ := d; replace j := ex (Option.filter_eq_some_iff.1 j).1; obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 l.symm
    have i : ids z ≠ [] := fun w => n (by show names _ ((ids z).headD 0) [] = []; rw [w]; rfl)
    refine ⟨by simp only [id0, nts, e, eq]; rfl, by simp [eq], fun _ w => ?_, fun _ => ⟨z, e, i⟩⟩; cases e.symm.trans w
    exact ⟨j.2 rfl fun w => i (by simp only [secLeaves, ids] at w ⊢; cases h : z.ins; rfl; rw [h, map_cons, eraseDups_cons] at w; cases w), j.1⟩
variable {F sp} (t : FitP cf X F sp) (O : DOk (S := setup cf X) F) (dq : cf.dq = X.b0.d) (off : ∀ k, cf.d.P.off k = false) {G : HushGames.Env (netW cf X)} {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : Cs}
  (s : (planC cf X st F sp Y).Sub a) (sb : (callsK (specK off) F G Y).Sub a) (sn : (nameC cf X st Y).Sub a) (g : OnceLinks.Good (setup cf X) a)
include t O i s sb sn g in
theorem drew_firm {p q z y} (h : Drew U G p q (.pay z 0) y) : ∃ x, Firm cf (FixedLane.cz.lim a.B) a.D (plOf x) ∧ (linkK cf X st).prog.about q = (plOf x).txid cf ∧ z.name ≠ [] ∧ z.name = names cf.d.o (id0 x) (nts x) ∧
    SingleDevice.inC cf.d.o (id0 x) (nts x) ⊆ a.D ∧ id0 x < 2 ^ 256 ∧ ∃ r, q.2 = .press r x := by
  obtain ⟨c, q⟩ := q; have k := lawK_kind O off h; cases q <;> try exact k.elim
  rename_i r x; obtain ⟨w, -, co, pg, -, d, e, m, -⟩ := drew (V := specK off) i h.1; have A := askS sb m; obtain ⟨e1, e2⟩ := read_name e
  replace d := Option.map_eq_some_iff.1 d; obtain ⟨⟨_, v⟩, d, ⟨⟩⟩ := d; obtain ⟨f1, f2, f3, f4⟩ := press_firm (c := cf.for c 0) O.z d (e1 ▸ e2)
  obtain ⟨_, ⟨u, ak, -⟩, -⟩ : ∃ y, (∃ u, x.ask (cf.for c 0) co = some u ∧ _) ∧ _ := by simpa only [dPress, Option.bind_eq_some_iff] using d
  simp only [specK, askK, ak, Option.getD_some] at A; obtain ⟨-, l, k, -⟩ := ask_inv ak; have cl := clean t s g
  have ic : SingleDevice.inC cf.d.o (id0 x) (nts x) ⊆ a.D := fun _ j => sn.D (mem_flatMap.2 ⟨_, i.rq h.1.1, j⟩)
  refine ⟨x, ⟨fun y j => ?_, fun b j => ?_, fun n => f4 (Option.map_eq_none_iff.1 n)⟩, by show txOf cf x.q x.sec = _; unfold plOf Pl.txid; cases x.q <;> rfl, e2, e1.trans f1, ic, ?_, r, rfl⟩
  · obtain ⟨q, e, rfl⟩ := Option.map_eq_some_iff.1 j; obtain ⟨⟨B, mb, b, m', sg⟩, fe, wh, ln⟩ := f2 q e; obtain ⟨_, sg⟩ := Option.isSome_iff_exists.1 sg
    obtain ⟨_, _, _, e', k⟩ := k.resolve_right fun ⟨_, k, _⟩ => by simp [k] at e
    cases e.symm.trans e'; rw [(O.same m').1] at sg; rw [k] at A; obtain ⟨T, mt, eb⟩ := O.row B mb; rw [eb] at sg; have c' : Cx cf.d.o _ a.D := ⟨g.nc, t.tie.num, F.ok T⟩
    have dc : devC (F.N T).sc _ q ⊆ a.D := fun _ u => A.D (mem_append_right _ (mem_flatMap.2 ⟨T, mt, u⟩))
    refine ⟨⟨_, _, cl.cx.dev c' (c'.sign sg dc).2.2⟩, ?_, wh, ln, fun n m => ⟨_, ic (mem_append_right _ (mem_flatMap.2 ⟨n, mem_flatMap.2 ⟨q, Option.mem_toList.2 e, m⟩, mem_cons_self⟩)), rfl⟩⟩
    obtain ⟨_, fe⟩ := Option.isSome_iff_exists.1 fe; obtain ⟨v, fe, -⟩ := Option.bind_eq_some_iff.1 fe; exact ⟨v, mem_of_getLast? fe, by show _ = Option.getD (Option.map _ q.cells.getLast?) _; rw [fe]; rfl⟩
  · replace j : x.sec = some b := j; rw [j] at l; have cs : cSec FixedLane.cz ((x.y, false, b), txK (setup cf X) u.2) ⊆ a.B := fun _ m => A.B (mem_flatMap.2 ⟨_, Option.mem_toList.2 l, mem_append_left _ m⟩)
    have e := (sec_lim cs).1; have y := e ▸ (f3 b j).1; refine ⟨e, y, (f3 b j).2, fun n => ?_⟩
    obtain ⟨_, p, q, -⟩ := dig_val cl e y; obtain ⟨_, -, p⟩ := Option.bind_eq_some_iff.1 p; obtain ⟨m, -, rfl⟩ := lim_val t.lane p; rw [W4.ofNat_toNat] at q; exact g.ncL.ne m (q.symm.trans (n.trans t.z.symm))
  · unfold id0; cases e : x.sec; exact Nat.two_pow_pos _; exact dig_ids (f3 _ e).1
include t O i s sb sn g in
/-- LawN -/
theorem law_name {p p' q q' z z' y y' c} (h : Drew U G p q (.pay z 0) y) (h' : Drew U G p' q' (.pay z' 0) y') (e : z.name = z'.name) (u : U.ch c)
    (v : (linkK cf X st).prog.about q ∈ mined c) (v' : (linkK cf X st).prog.about q' ∈ mined c) : (linkK cf X st).prog.about q = (linkK cf X st).prog.about q' := by
  obtain ⟨x, f, b, n, m, d, r, -⟩ := drew_firm t O off i s sb sn g h; obtain ⟨x', f', b', -, m', d', r', -⟩ := drew_firm t O off i s sb sn g h'; rw [b] at v ⊢; rw [b'] at v' ⊢
  obtain ⟨w, k⟩ := exists_mem_of_ne_nil _ n
  have c1 (x : Rq) (z : id0 x ≠ 0) : .ofNat (id0 x) ∈ (plOf x).ins cf := mem_append_right _ (by
    revert z; show _ → _ ∈ flatMap _ x.sec.toList; unfold id0 ids; rcases x.sec with _ | ⟨_, _, _, _ | _, _⟩ <;> simp [coinW])
  have c2 (x : Rq) {n} (z : n ∈ nts x) : n.cm cf.d.o ∈ (plOf x).ins cf := mem_append_left _ (let ⟨q, a, b⟩ := mem_flatMap.1 z
    mem_flatMap.2 ⟨_, Option.mem_toList.2 (congrArg (Option.map _) (Option.mem_toList.1 a)), mem_map_of_mem b⟩)
  have ⟨j, l, l'⟩ : ∃ j ∈ (plOf x).ins cf, j ∈ (plOf x').ins cf := (SingleDevice.name_in (clean t s g).cx d d' ⟨r, r'⟩ (m ▸ k) (m' ▸ e ▸ k)).elim (fun ⟨a, b⟩ => ⟨_, c1 x a, b ▸ c1 x' (b ▸ a)⟩) fun ⟨_, a, b⟩ => ⟨_, c2 x a, c2 x' b⟩
  obtain _ | ⟨b, c⟩ := c; cases v
  have mm {b' r} (e : b' :: r <:+ b :: c) : (resK cf X r b', (cutG b'.2.2).1) ∈ gOf cf X (b :: c) := by obtain ⟨p, e⟩ := e; obtain ⟨_, q⟩ := gOf_app (cf := cf) (X := X) (c := b' :: r) p; rw [← e, q]; exact mem_append_right _ mem_cons_self
  obtain ⟨_, _, _, _, R, -⟩ := gr t i s g u; obtain ⟨_, _, e, -, w⟩ := mined_has t i s g u v; obtain ⟨_, _, e', -, w'⟩ := mined_has t i s g u v'
  exact meet_g (clean t s g) R (mm e) (mm e') f f' w w' l l'
include t O in
/-- the law is exactly LawN -/
theorem lawN_gives : Gives (fun G Y => .join [planC cf X st F sp Y, callsK (specK off) F G Y, nameC cf X st Y]) fun G (U : Univ (linkK cf X st).prog) =>
    ∀ {p p' q q' z z' y y' c}, Drew U G p q (.pay z 0) y → Drew U G p' q' (.pay z' 0) y' → z.name = z'.name → U.ch c → (linkK cf X st).prog.about q ∈ mined c → (linkK cf X st).prog.about q' ∈ mined c →
      (linkK cf X st).prog.about q = (linkK cf X st).prog.about q' :=
  ⟨fun _ _ => .join (forall_mem_cons.2 ⟨planC_wf t _, forall_mem_cons.2 ⟨calls_wf fun n => (t.tie.tg n).a, forall_mem_singleton.2 (nameC_wf _)⟩⟩),
    fun G ms _ _ s g => law_name t O off (of_in G ms) (s.of_join (.head _)) (s.of_join (.tail _ (.head _))) (s.of_join (.tail _ (.tail _ (.head _)))) g⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_name
#print axioms WalletNet.PlanLaws.lawN_gives
