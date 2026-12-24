import FlatLookup.ScanClosureSync
import FlatLookup.FlatCompleteness
import LedgerRules.DefaultMemoExample
/-! Scene and non-vacuity of paid_at, lit_any, named, join, spends: mix hash, toy KEM, epochs of 2 blocks. A = 1 and B = 2 are of kind 1, C = 3 and M = 4 of kind 0.
    A deposits; A pays B, C and itself; C pays B; B spends under memo 1 (no mark). B's cache: marks only; a FAKE top; the cut; entries in two parts; a void Get; paid debts and rows below 2 dropped; words on a table
    across an epoch edge. -/
namespace LedgerRules.Safe.Flat
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.ChainCircuits.PS LedgerRules.Safe.Demo List LookupSessions
set_option maxRecDepth 100000
abbrev O := kS.o
abbrev Pk := kS.P
def Po (n : Nat) : Par := { Pk with off := (· == .slot n) }
def F0 : FL Nat := ⟨{ toy with ver := 9 }, fun _ => 2, (if · = 0 then 2 else 3), fun c n => c ≤ 3 && 3 + 8 * c ≤ n, 0,
  fun b A a => mix 252 [b.toNat, A, a] % 2 ^ 64, fun f k n => mix (if f then 254 else 255) [k, n], fun k b A a => mix 254 [k, b.toNat, A, a]⟩
def kd (u : Nat) : Nat := if u < 3 then 1 else 0
def sd (u : Nat) := seedK O Pk (kd u) u
abbrev av (u : Nat) := au (sd u)
abbrev vw (u : Nat) := vr (sd u)
def jx (u z : Nat) := F0.issue O (kd u) (F0.ik O (vw u)) z
def ad (u z : Nat) := F0.adr O Pk (kd u) (av u) (vw u) (jx u z)
structure Sc extends Scn Nat where
  lg : List (SReq Nat × List (ChainCircuits.Payee Nat)) := []
def Sc.run (s : Sc) (u : Nat) (p : Plan Nat × List (ChainCircuits.Payee Nat)) (fee : Nat) : Option Sc := do
  let (b, t) ← { s.toScn with log := (p.1.au, p.1.q.msg O Pk) :: s.log }.prove kS (HS kS) (fun j => (pakV O (av u) (vw u) j).nk) p.1 fee
  pure ⟨t.mine [b], (p.1.q, p.2) :: s.lg⟩
abbrev Sc.ar (s : Sc) := arch O Pk (HS kS) s.ch
def held (s : Sc) (u : Nat) (P := Pk) (F := F0) := (F.found O P (kd u) (av u) (vw u) toy (rows s.ch) []).filter fun g => accept O Pk (HS kS) s.ar (pakV O (av u) (vw u) g.j) g.nt
/-- u pays from its notes of value i, restored from keys and chain -/
def ask (s : Sc) (u i : Nat) (ys : List (Adr Nat × U × List Nat)) (cap z : Nat) : PS.Ask Nat :=
  ⟨((held s u).filter (·.nt.v.toNat == i)).map fun g => ((0, g.j), g.nt), ys, 0, .ofNat cap, .ofNat (i - (ys.map (·.2.1.toNat)).sum - cap), {}, 0, z⟩
def plan (s : Sc) (u : Nat) (r : PS.Ask Nat) (P := Pk) := F0.build O P box (kd u) .ofNat (fun _ => true) (av u) (vw u) (Pk.x s.ch.length) r
def send (s : Sc) (u : Nat) (r : PS.Ask Nat) (fee : Nat) : Option Sc := do s.run u (← plan s u r) fee
def depositAsk (c := 2) : PS.Ask Nat := ⟨[], [], -100, 10, 90, { coin := c }, 0, 77⟩
def s0 : Sc := (send {} 1 depositAsk 3).getD {}
def tale : Sc := Option.getD (do
  let s ← send s0 1 (ask s0 1 90 [(ad 2 5, 30, [42]), (ad 3 6, 20, [43]), (F0.X.self O Pk (av 1) (vw 1) 9, 10, [0])] 5 78) 2
  let s ← send s 3 (ask s 3 20 [(ad 2 7, 12, [44])] 3 79) 1
  s.run 2 (← Vs.build O Pk box (.inl toy) .ofNat (fun _ => true) (av 2) (vw 2) (Pk.x 3) (ask s 2 30 [] 4 80)) 1) {}
abbrev Wal := Fs (Fl Nat) (Rwb Nat) Nat
abbrev Box := Srv (Fl Nat) (Rwb Nat) Nat ((Bool × Nat) × Nat)
abbrev sy (u : Nat) (P := Pk) := F0.sy O P (HS kS) 1 1 (kd u) (av u) (vw u)
/-- 2 salted bits in clear: false passes are common -/
def pre (T : LookupSessions.Tab) (n : Bool × Nat) (t : Nat) : Nat := mix 402 [T.2, n.2, t] % 4
variable (u : Nat) (bs : List (Rwb Nat)) (P : Par)
def unit (h lo b : Nat) (pi : Bool × Nat → Bool) : Job.Unit ((Bool × Nat) × Nat) :=
  ⟨h, b, fun _ => false, [(lo, b)], fun T => F0.names O (kd u) (vw u) pre T ((F0.occ O Pk pre bs T).filter (pi ·.1))⟩
def nm (h lo b : Nat) (pi : Bool × Nat → Bool) (w : Wal) (x : Box := (sy u).ideal bs []) := (sy u P).stepN x w 9 (unit u bs h lo b pi) lo (F0.part O pi true)
def wd (h : Nat) (tp : List (LookupSessions.Tab × List LookupSessions.Tab)) (w : Wal) (x : Box := (sy u).ideal bs []) := (sy u P).stepW x w h tp (F0.notes O P (HS kS) 1 1 (kd u) (av u) (vw u) w h)
def gt (w : Wal) (vg : Nat → Bool := fun _ => false) := (sy u P).stepG ((sy u).ideal bs [] (vg := fun _ => vg)) w ((w.debts.filter (!(sy u P).paid w ·)).map (·.2))
def vals (l : List (Fl Nat)) := l.filterMap fun | .hld _ g => some g.nt.v.toNat | _ => none
def bal (w : Wal) := (vals (F0.notes O P (HS kS) 1 1 (kd u) (av u) (vw u) w 4), vals (F0.funds O P (HS kS) 1 1 (kd u) (av u) (vw u) w 4))
/-- true below 2; then an invalid block with the body of block 1 again -/
def fake := bs.take 2 ++ bs[1]?.toList.map fun b => (2, b.2)
def afterFake : Option Wal := do wd u (fake bs) P 4 [((0, 4), [(0, 2), (2, 4)])] (gt u (fake bs) P (← nm u (fake bs) P 4 1 4 (fun _ => true) (← nm u bs P 2 0 2 (·.1) {})))
def afterNames (w : Wal) : Option Wal := do
  nm u bs P 4 2 4 (fun _ => true) (← nm u bs P 3 0 2 (fun n => !n.1 && n.2 % 2 == 0) (← nm u bs P 3 0 2 (fun n => !n.1 && n.2 % 2 != 0) ((sy u P).cutF w 2)))
def tidy (w : Wal) : Wal := { w with debts := w.debts.filter (!(sy u P).paid w ·) }
def afterWords (w : Wal) : Option Wal := (wd u bs P 4 [((0, 4), [(0, 2), (2, 4)])] ((sy u P).gcF (tidy u P (gt u bs P (gt u bs P w (· == 2)))) 3 2)).map (gt u bs P)
def hist : Option Wal := (afterFake u bs P).bind (afterNames u bs P) |>.bind (afterWords u bs P)
def deny (x : Box) : Box := { x with look := fun _ _ _ _ => .out fun _ => [] }
def okH (w : Wal) : Bool := w.debts.all (fun d => d.1 ≤ 4 && d.2.2.isRight && (sy u).paid w d) && w.none.all (·.1 ≤ 4)
variable {u bs}
theorem reads (k : kd u ≠ 0) {h lo b pi} (l : b ≤ h) : (sy u).Reads bs [] ((sy u).ideal bs []) (unit u bs h lo b pi) lo (F0.part O pi true) :=
  ⟨Sy.ideal_exact, forall_mem_singleton.2 l, fun _ v => ⟨_, .head _, v⟩, nofun, fun _ _ => named kS.ok.on k, fun _ _ _ => nofun⟩
theorem nm_read {h lo b pi w w' x} (e : nm u bs Pk h lo b pi w x = some w') : w'.read = (h, (lo, b), F0.part O pi true) :: w.read := by
  simp only [nm, Sy.stepN, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, _, _, _, rfl⟩ := e; rfl
theorem wd_inv {h tp w w' x} (e : wd u bs Pk h tp w x = some w') : w'.read = w.read ∧ w'.floor = w.floor ∧ w.debts ⊆ w'.debts := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨rfl, rfl, subset_append_left ..⟩
theorem wd_kept {h tp w w' t} (k : (sy u).Kept bs [] True t w) (p : (sy u).Parts h tp) (e : wd u bs Pk h tp w = some w') : (sy u).Kept bs [] True t (gt u bs Pk w') :=
  .gets (.words k (fun _ _ => ⟨Sy.ideal_exact, p⟩) e) Sy.ideal_exact.paths
theorem ended (k : kd u ≠ 0) {w} (e : hist u bs Pk = some w) (z : okH u w = true) : Ended O Pk (HS kS) F0 1 1 (kd u) (av u) (vw u) bs toy [] 4 0 4 w := by
  simp only [hist, afterFake, afterNames, afterWords, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨w6, ⟨w3, ⟨w1, e1, w2, e2, e3⟩, w4, e4, w5, e5, e6⟩, w7, e7, rfl⟩ := e
  simp only [okH, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at z
  have pf {vd vg} : (sy u).Paths bs [] ((sy u).ideal (fake bs) [] vd vg) 2 := ⟨fun n j r e l => by
    have e := (Sy.ideal_exact (Y := sy u) (ex := [])).get n j r e
    rw [fake, getElem?_append] at e; split at e
    · rw [getElem?_take] at e; exact (Option.ite_none_right_eq_some.1 e).2
    · obtain ⟨_, _, rfl⟩ := mem_map.1 (mem_of_getElem? e); exact (Nat.lt_irrefl _ l).elim, fun _ e => by cases e; nofun⟩
  have pt {vd vg t} : (sy u).Paths bs [] ((sy u).ideal bs [] vd vg) t := Sy.ideal_exact.paths
  have r3 : w3.read = w2.read := by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e3; rfl
  have r6 : w6.read = [(4, (2, 4), F0.part O (fun _ => true) true), (3, (0, 2), F0.part O (fun n => !n.1 && n.2 % 2 == 0) true),
      (3, (0, 2), F0.part O (fun n => !n.1 && n.2 % 2 != 0) true), (2, (0, 2), F0.part O (·.1) true)] := by
    rw [nm_read e6, nm_read e5, nm_read e4, Sy.cutF, r3, nm_read e2, nm_read e1]; rfl
  have k6 : (sy u).Kept bs [] True 4 w6 := .names (.names (.names (.cut (tr := 2) (.words (.gets (.names (.names .nil pt (fun _ _ => reads k (by decide)) (.of rfl e1)) pf
    (fun _ l => absurd l (show ¬ 4 ≤ 2 by decide)) (.of rfl e2)) pf) (fun _ l => absurd l (by decide)) e3) (.inl (Nat.le_refl _))) pt (fun _ _ => reads k (by decide)) (.of rfl e4)) pt
    (fun _ _ => reads k (by decide)) (.of rfl e5)) pt (fun _ _ => reads k (by decide)) (.of rfl e6)
  have k7 : (sy u).Kept bs [] True 4 (gt u bs Pk (gt u bs Pk w6 (· == 2))) := .gets (.gets k6 pt) pt
  replace r6 : (gt u bs Pk (gt u bs Pk w6 (· == 2))).read = _ := r6
  generalize gt u bs Pk (gt u bs Pk w6 (· == 2)) = v at *
  have k8 : (sy u).Kept bs [] True 4 (tidy u Pk v) := .less k7 (fun y m _ _ v => ⟨y, m, Nat.le_refl _, v⟩) filter_sublist.subset
    (fun y m => (Bool.eq_false_or_eq_true _).symm.imp (fun c => mem_filter.2 ⟨m, congrArg not c⟩) .inl) fun y m _ v => ⟨y, m, Nat.le_refl _, rfl, v⟩
  replace r6 : (tidy u Pk v).read = _ := r6
  generalize tidy u Pk v = v at *
  obtain ⟨r7, f7, d7⟩ := wd_inv e7
  have k9 : (sy u).Kept bs [] True 4 ((sy u).gcF v 3 2) := .gc (bd := 0) k8 (by decide) (fun i _ l => .inr fun y => by
      simp only [r6, exists_mem_cons_iff, Rl.at, Bool.and_eq_true, Sy.inT_iff]
      obtain _ | ⟨c, r⟩ := y <;> simp only [FL.part]
      · simp; omega
      · cases r == 0 <;> simp <;> omega)
    fun _ _ => ⟨⟨fun _ _ => nofun, nofun⟩, fun d m c => by have := (z.1 d (d7 m)).1.2; obtain ⟨_, _, _ | _⟩ := d; exact (Bool.false_ne_true this).elim; exact (Bool.false_ne_true c).elim⟩
  refine ⟨wd_kept k9 ?_ e7, ⟨show ∀ y ∈ w7.read, _ by rw [r7, Sy.gcF, r6]; simp, fun d m => (z.1 d m).1.1, z.2⟩, Nat.le_refl _,
    ⟨fun _ _ => nofun, nofun⟩, fun i _ l => (Nat.lt_or_ge i 2).imp (⟨(3, 2), show _ ∈ w7.floor from f7 ▸ .head _, by decide, ·⟩) fun c y => ⟨(4, (2, 4), F0.part O (fun _ => true) true),
      show _ ∈ w7.read by rw [r7, Sy.gcF, r6]; exact .head _, Nat.le_refl _, Bool.and_eq_true_iff.2 ⟨Sy.inT_iff.2 ⟨c, l⟩, by cases y <;> rfl⟩⟩, fun d m _ => .inl (z.1 d m).2⟩
  simp only [Sy.Parts, forall_mem_cons, not_mem_nil, false_imp_iff, implies_true, and_true, Sy.inT_iff, show (sy u).E = 2 from rfl]
  exact ⟨Nat.le_refl _, fun _ _ => by omega, fun _ _ => by omega⟩
def Mn : List (Mean Nat) := [⟨1, av 2, vw 2, jx 2 5, 30⟩, ⟨0, av 3, vw 3, jx 3 6, 20⟩]
def pr (l : SReq Nat × List (ChainCircuits.Payee Nat)) (P := Pk) := FL.press O P tE (F0.chk O P 1 l.2) 1 (sd 1) R0 l.2 (cd (sd 1)) ((cd (sd 1)).tag O 1 (sd 1)) none false l.1 none
def more (s : Sc) := s.lg.flatMap (fun l => devC (NS kS).sc (av 1) l.1 ++ FL.calls O Pk F0 l.2 Mn) ++ readC O Pk F0 1 (av 2) (vw 2) toy [] (NS kS).nfC s.ch
theorem sub {B} {s : Scn Nat} : B ⊆ Demo.calls kS B s := fun _ m => mem_append_left _ (mem_append_right _ m)
theorem wit {B t} {s : Scn Nat} (bo : bareOk kS s = true) (bt : BT.ok kS t (Demo.calls kS B s) = true) : ∃ Z, Cx O Pk (Demo.calls kS B s) ∧
    (Fam.const box (NS kS) kS.ok).Ok (· ∈ s.log) (Demo.calls kS B s) (leaves O Pk s.ch) (views O Pk s.ch) Z [] ∧ Z.map (fun y => (y.t, y.b)) = rows s.ch := by
  obtain ⟨c, Z, zb, H, _⟩ := (bare_ex bo _).of_nc (BT.nc bt)
  have := rows_eq (ch := s.ch.map (·, [])) (Fm := Fam.const box (NS kS) kS.ok) (by simpa [viewsM, views, Fam.mb, Function.comp_def] using H.fam c) (by simpa [Function.comp_def] using zb)
  exact ⟨Z, c, H.fam c, by simpa [Function.comp_def] using this⟩
theorem mn : ∀ m ∈ Mn, F0.X.has m.j = true ∧ kind m.j = m.kd ∧ 0 < F0.q m.kd :=
  forall_mem_cons.2 ⟨⟨(issue_ok (by decide)).1, (issue_ok (by decide)).2, by decide⟩, forall_mem_singleton.2 ⟨(issue_ok (by decide)).1, (issue_ok (by decide)).2, by decide⟩⟩
def okL (s : Sc) (t : BT Nat) : Bool := bareOk kS s.toScn && BT.ok kS t (Demo.calls kS (more s) s.toScn) && s.ch.length == 4 && (hist 1 (rows s.ch) Pk).any (okH 1) &&
  (hist 2 (rows s.ch) Pk).any (fun w => okH 2 w && ((sy 2).close w.met 4).any (fun | x@(.hld _ g) => g.nt.v == 12 && (sy 2).clean w 4 x | _ => false) &&
    ((sy 2).close w.met 4).any fun | x@(.hld _ g) => g.nt.v == 30 && w.debts.any (·.2.2 = .inr ((sy 2).wd x 2)) | _ => false) &&
  s.lg.any fun l => (pr l).any fun r => DefaultFormat.approves (Mn.map (·.pg O Pk F0)) none r.2 && (rows s.ch).any fun b => r.1.1.1.1.txid == b.2.m O Pk && b.1 == 1 &&
    r.1.1.1.1.chg.any fun n => (atFee n b.2.fee.toNat).v == 3
attribute [local irreducible] cd sd mix jx hist Demo.calls in
theorem inst {s t} (h : okL s t = true) : ∃ b ∈ rows s.ch, ∃ a w, hist 1 (rows s.ch) Pk = some a ∧ hist 2 (rows s.ch) Pk = some w ∧
    (∃ g, g.nt.v = 3 ∧ .hld 1 g ∈ (sy 1).close a.met 4) ∧ (∃ g, g.nt.v = 30 ∧ .hld 1 g ∈ (sy 2).close w.met 4) ∧ (∃ g ∈ F0.scan O Pk 0 (av 3) (vw 3) b.2, g.nt.v = 20) ∧
    (∃ g, g.nt.v = 12 ∧ s.ar.live O Pk (HS kS) (nk O Pk (av 2) (vw 2) g) = true) ∧
    ∃ g i n, g.nt.v = 30 ∧ .spt i g ∈ (sy 2).close w.met n ∧ s.ar.live O Pk (HS kS) (nk O Pk (av 2) (vw 2) g) = false := by
  simp only [okL, Option.any_eq_true, any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨bo, bt⟩, n4⟩, a, ea, za⟩, w, ew, ⟨zw, x1, m1, t1⟩, x2, m2, t2⟩, l, ml, r, p, ap, b, mb, ⟨e, b1⟩, n, cn, vn⟩ := h
  obtain ⟨Z, c, H, er⟩ := wit bo bt
  have sb := append_subset.1 fun _ (m : _ ∈ more s) => show _ ∈ Demo.calls kS (more s) s.toScn from sub m
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ mb)
  have f := (paid_at (F := F0) (Fm := Fam.const box (NS kS) kS.ok) (t := 0) (kd := 1) c ⟨toy_law.1, toy_law.2, by decide⟩ (H.body z mz).1 (fun _ _ _ => id) p ap mn
    (fun _ q => sb.1 (mem_flatMap.2 ⟨l, ml, q⟩)) e).imp (Cr' := fun k a v n => Gets O Pk F0 z.b k a v n ∧ True) fun _ _ _ _ g => ⟨g, trivial⟩
  have cr {Cr} (f : Paid O Pk F0 Cr 1 (av 1) (vw 1) z.b r.1.1.1.1 r.2 Mn) (m) (u : m ∈ Mn) : ∃ n : Note Nat, n.v = m.v ∧ Cr m.kd m.au m.vr n := by
    obtain ⟨_, _, _, _, _, _, a, b⟩ := f
    obtain ⟨x, v, e⟩ := mem_map.1 (a.symm.subset (mem_map_of_mem u))
    exact ⟨x.1, congrArg Prod.snd e, (b x v m u (congrArg Prod.fst e).symm).2.resolve_right fun ⟨_, _, bad⟩ => toy_ok _ _ bad⟩
  have EA := ended (by decide) ea za; have EB := ended (by decide) ew zw
  have l4 : z.t < 4 := Nat.lt_of_le_of_lt (Nat.le_of_eq b1) (by decide)
  obtain ⟨_, cn'⟩ := (bareOk_iff bo).1
  have lt := lit_any (pg := 1) (t0 := 1) (by decide) c H er cn'.arch.2.1 sb.2 nofun
  obtain ⟨g1, a1, a2⟩ := (join (b := (z.t, z.b)) c.ok.on (by decide) (by decide) EA mb l4 f).2.1 n cn rfl
  obtain ⟨_, b2, b3⟩ := cr (join (b := (z.t, z.b)) c.ok.on (by decide) (by decide) EB mb l4 f) _ (.head _)
  obtain ⟨g2, rfl, b4⟩ := b3 rfl
  obtain ⟨_, c2, ⟨g3, c3, rfl⟩, _⟩ := cr f _ (.tail _ (.head _))
  refine ⟨_, mb, a, w, ea, ew, ⟨g1, a1 ▸ vn, b1 ▸ a2⟩, ⟨g2, b2, b1 ▸ b4⟩, ⟨g3, c3, c2⟩, ?_, ?_⟩
  · cases x1 <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at t1
    exact ⟨_, t1.1, ((spends c.ok.on (by decide) (by decide) lt EB.kept EB.hdr (Nat.le_refl _) m1).2.1 t1.2).2 (Nat.le_of_eq n4)⟩
  · cases x2 <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, any_eq_true, decide_eq_true_eq] at t2
    obtain ⟨v, d, md, ed⟩ := t2
    obtain ⟨p1, p2⟩ := (spends c.ok.on (by decide) (by decide) lt EB.kept EB.hdr (Nat.le_refl _) m2).2.2 d md 2 (n4 ▸ by decide) ed
    exact let ⟨i, p3⟩ := p2 (Bool.and_eq_true_iff.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 zw).1 d md)).2; ⟨_, i, _, v, p3, p1⟩
/-- memo words; scan balances; (notes, fundable) of A and B after the fake top, the names, the end -/
def trace (s : Sc) := let bs := rows s.ch; (bs.map (·.2.memo.length), [1, 2, 3].map fun u => (held s u).map (·.nt.v.toNat),
  [1, 2].map fun u => [afterFake u bs Pk, (afterFake u bs Pk).bind (afterNames u bs Pk), hist u bs Pk].filterMap (·.map (bal u Pk)))
end LedgerRules.Safe.Flat
#print axioms LedgerRules.Safe.Flat.inst
