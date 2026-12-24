import PlainWords.PlainStatements
import PlainWords.ChecksGivePlain
import RecursiveNode.TruthSoundness
import LedgerRules.CachedHistory
import LedgerRules.NodeStampCheck
/-! The plain words are the model's: V, S, lifts, words, each as an equivalence; a derivation gives the plain facts. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace PlainRecursion
open LedgerRules.ChainCircuits Kit LedgerRules.Safe List
variable {o : LedgerRules.Ops W4} [Like o]
attribute [local irreducible] H chid QuadByteHash.p12 ByteBridge.hash ByteBridge.cmp kaB finB opsQuadK
theorem zo : zero o = .z := oz
theorem hH {t} (h : t < 64 ∨ 68 < t) (xs) : o.H t xs = H t xs := Like.h h xs
theorem clean {D : List Call} (t : ∀ a ∈ D, a.1 < 64 ∨ 68 < a.1) : NC o.H (zero o) D ↔ Clean D :=
  ⟨fun h => ⟨fun a p b q e => h.inj a p b q (by rw [hH (t a p), hH (t b q)]; exact e), fun a p e => h.nz a p (by rw [hH (t a p), zo]; exact e)⟩,
   fun h => ⟨fun a p b q e => h.1 a p b q (by rwa [hH (t a p), hH (t b q)] at e), fun a p e => h.2 a p (by rwa [hH (t a p), zo] at e)⟩⟩
theorem Clean.mono {D E : List Call} (h : Clean D) (s : E ⊆ D) : Clean E := ⟨fun a p b q => h.1 a (s p) b (s q), fun a p => h.2 a (s p)⟩
theorem dC_eq (x) : LedgerRules.RecursiveRows.dvC o x = dC x := by simp only [LedgerRules.RecursiveRows.dvC, dC, VPub.words, VPub.on, opk, obits, on1]
theorem fC_eq (y) : LedgerRules.RecursiveRows.dsC o y = fC y := by simp only [LedgerRules.RecursiveRows.dsC, fC, on1]
theorem item_eq (x) : itemV (val o) x = H 27 [hv (dC x), x.anc] := by
  simp only [itemV, VPub.words, VPub.on, opk, obits, ocN, on1, oH (t := DomainTagNumber.it) (by decide), oH (t := DomainTagNumber.DV) (by decide), hv, dC]
theorem outer {x : VPub W4 U Bool} {w : VWit W4 U Bool} (hl : w.hist.length = 12) : testCfg.P.ok (cut.out.chk (val o) w.hr w.e ((x.on.zip w.pos).map fun q => ((val o).and q.1 (q.2.key (val o) testCfg.P w.e).1, (q.2.key (val o) testCfg.P w.e).2)) w.hist) = true ↔
    ∀ q ∈ (qs x w).zip (w.hist.drop 8), (q.1.1 → q.1.2.sp → birth q.1.2 < w.e → ∃ j < 8, q.2.bs.getD j false) ∧ ∀ j < 8, q.2.bs.getD j false → ∃ lo ≤ birth q.1.2, port w j = (true, kaB 1 chid (mk q.1.2), lo) := by
  change testCfg.P.ok (outerQuad (val o) false true w.e (w.hist.take 8) (List.zip _ (w.hist.drop 8))) = true ↔ _
  have e : (w.hist.take 8).zipIdx = (range 8).map fun j => (w.hist.getD j ⟨[], [], [], []⟩, j) := by
    generalize w.hist = h at hl; match h, hl with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
  simp only [outerQuad, e, zip_map_left, lo0, oka, pkey, ole, olt, oand, Par.ok, off, Bool.false_or, all_flatMap, all_cons, all_nil, all_map, Chk.ok, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    all_eq_true, imp_or, anyB_eq, map_map, mem_map, mem_range, if_true, Bool.false_eq_true, if_false, decide_eq_true_eq, Function.comp, Prod.map, id, rw_eq, Row.b, Row.n, ocB, ocN, and_imp, port, Prod.mk.injEq]
  refine forall₂_congr fun q _ => and_congr_right' (forall₂_congr fun j _ => ⟨fun h b => ⟨_, h.2.2 b, h.1 b, h.2.1 b, rfl⟩, fun h => ⟨fun b => ?_, fun b => ?_, fun b => ?_⟩⟩) <;> obtain ⟨_, p, q, r, rfl⟩ := h b <;> assumption
/-- V -/
theorem v_iff {Au x w} : (R o testCfg.P (CachedHistory.outQuad testCfg.P true 13 8) Au (.v x) (.v [] w)).isSome ↔ VOut x w (H 27 [hv (dC x), x.anc]) ∧ Picks x w := by
  rw [show CachedHistory.outQuad testCfg.P true 13 8 = cut.out from rfl, R_v, Option.isSome_ite, Bool.and_eq_true, ← item_eq (o := o) x]
  have hl : w.hist.map Row.shape = .replicate 8 (1, 1, 1, 0) ++ .replicate 4 (0, 0, 8, 0) → w.hist.length = 12 := fun s => by have := congrArg length s; rw [length_map] at this; exact this
  refine ⟨fun ⟨s, h⟩ => ⟨v_plain s h, ?_⟩, fun ⟨v, ⟨s3, s4⟩, p⟩ => ⟨?_, ?_⟩⟩
  · simp only [VIn.shape, VWit.shape, Bool.and_eq_true, beq_iff_eq, all_eq_true] at s
    rw [V, ok_app, Bool.and_eq_true] at h
    exact ⟨⟨fun p m => (s.2.1.2 p m).2, s.2.2⟩, (outer (hl s.2.2)).1 h.2⟩
  · simp only [VIn.shape, VWit.shape, Bool.and_eq_true, beq_iff_eq, all_eq_true]
    exact ⟨v.len.1, ⟨v.len.2.1, fun p m => ⟨v.len.2.2 p m, s3 p m⟩⟩, s4⟩
  rw [V, ok_app, ok_app, Bool.and_eq_true, Bool.and_eq_true]
  have cl : w.clr (val o) x = clear x w := rfl
  obtain ⟨-, -, ⟨a1, a2⟩, a3, a4, ⟨a5, a6, a7, a8, a9, b5⟩, ⟨a11, a14, a13, a12, a15, b1⟩, b2, b4, -⟩ := v
  refine ⟨⟨?_, ?_⟩, (outer (hl s4)).2 p⟩
  · simp only [Par.ok, off, all_cons, all_nil, Chk.ok, ott, Bool.false_or, Bool.not_true, Bool.and_true, Bool.and_eq_true, beq_iff_eq, ole, lcell, cl, ancOf, cmOf, u_eq, uN_eq, on1, ocN, onot, osub,
      oH (t := DomainTagNumber.an) (by decide), oH (t := DomainTagNumber.r) (by decide), oH (t := DomainTagNumber.cm) (by decide), Bool.or_eq_true, Bool.not_eq_true', imp_or, Bool.not_not]
    refine ⟨a1, a2, a3, ?_, a5, a6, by cases z : w.nw; exact .inr (a7 z); exact .inl rfl, a8, fun z => (a9 z).1, fun z => (a9 z).2, a11, a12, a13, a14, a15⟩
    rw [a4]; simp only [VWit.link, rkOf, map_u, cl, feeDesc, u_eq, uN_eq, on2, oz, pa, osel, oselN, oadd, osub, oand, oor, onot, ocN, oH (t := DomainTagNumber.rk) (by decide), oH (t := DomainTagNumber.B) (by decide), oH (t := DomainTagNumber.f) (by decide), Kit.acts, Kit.sum, qs, VPub.on]
  · simp only [Par.ok, off, all_flatMap, Pos.cks, vt, Virt.empty, map_nil, append_nil, all_cons, all_nil, Chk.ok, ott, Bool.false_or, Bool.not_true, Bool.and_true, Bool.and_eq_true, beq_iff_eq, ole, all_eq_true,
      Pos.g0, Pos.g1, pkey, pleaf, pcm, pnf, isV, osel, oand, Pos.clr, Alg.inc, oadd, ocN, py, oclimb (t := DomainTagNumber.nd) (by decide), Bool.or_eq_true, Bool.not_eq_true', imp_or, Bool.false_eq_true, if_false]
    refine fun q m => ⟨b1 q m, fun t => ?_, fun t => ?_, fun t => b4 q m t.1 t.2, fun t => b5 q m t.1 t.2.1 t.2.2, ?_⟩
    · rw [b2 q m t]; cases z : q.2.sp <;> simp only [if_true, if_false, Bool.false_eq_true]
    · rw [b2 q m t]; cases z : q.2.sp <;> simp only [psi, z, if_true, if_false, Bool.false_eq_true]
    · simp
/-- lifts -/
theorem lift_iff {L a b} : (∃ ls, ls ⊆ L ∧ unlift o testCfg.P a ls = some b) ↔ Lifted L a b := by
  have e : ∀ a (l : LWit W4 U Bool), (l.path.length == testCfg.P.lgE + 2 && testCfg.P.ok (Lift (val o) testCfg.P a l)) = true ↔ l.path.length = 14 ∧ a = H 17 [num l.e, l.rt, l.hr, l.sp] ∧ climb 19 l.low l.path = l.sp := fun a l => by
    simp only [Lift, Par.ok, off, all_cons, all_nil, Chk.ok, ott, Bool.false_or, Bool.not_true, Bool.and_true, Bool.and_eq_true, beq_iff_eq, ancOf, uN_eq, on1, oH (t := DomainTagNumber.an) (by decide), oclimb (t := DomainTagNumber.sp) (by decide)]; rfl
  constructor
  · rintro ⟨ls, s, h⟩
    induction ls generalizing a with
    | nil => cases h; exact .same
    | cons l r ih => rw [unlift, Option.ite_none_right_eq_some, e] at h; exact h.1.2.1 ▸ .step (s (.head _)) h.1.1 h.1.2.2 (ih (cons_subset.1 s).2 h.2)
  · intro h
    induction h with
    | same => exact ⟨[], nil_subset _, rfl⟩
    | step m p q _ ih => obtain ⟨ls, s, h⟩ := ih; exact ⟨_ :: ls, cons_subset.2 ⟨m, s⟩, (if_pos ((e _ _).2 ⟨p, rfl, q⟩)).trans h⟩
theorem climbC_eq : ∀ p (x : W4), LedgerRules.Safe.climbC o DomainTagNumber.kn x p = climbC 193 x p
  | [], _ => rfl
  | (b, y) :: p, x => by
    have := climbC_eq p; unfold LedgerRules.Safe.climbC ndC at this ⊢
    cases b <;> simp only [LedgerRules.AppendTrees.calls, map_cons, this, LedgerRules.AppendTrees.arg, LedgerRules.AppendTrees.step, LedgerRules.Safe.nd, hH (o := o) (t := DomainTagNumber.kn) (by decide), climbC, hv, if_true, if_false, Bool.false_eq_true]
abbrev row (m : W4 × W4 × List (Bool × W4)) : Row W4 U Bool := ⟨[m.1, m.2.1], [], [], m.2.2⟩
theorem under {m rt} : ((row m).under (val o) rt).2.ok ↔ climb 193 (H 194 [m.1, m.2.1]) m.2.2 = rt := by
  simp only [Row.under, Chk.ok, ott, Bool.not_true, Bool.false_or, beq_iff_eq, oclimb (t := DomainTagNumber.kn) (by decide), oH (t := DomainTagNumber.kl) (by decide)]
theorem rowC_eq (m) : LedgerRules.Safe.rowC o [row m] = (194, [m.1, m.2.1]) :: climbC 193 (H 194 [m.1, m.2.1]) m.2.2 := by
  simp only [LedgerRules.Safe.rowC, flatMap_cons, flatMap_nil, append_nil, climbC_eq, hH (o := o) (t := DomainTagNumber.kl) (by decide)]
theorem isRow {r : Row W4 U Bool} (h : r.shape = (2, 0, 0, 4)) : r = row (r.ws.headD .z, r.ws.getD 1 .z, r.path) ∧ r.path.length = 4 := by
  obtain ⟨_, _, _, _⟩ := r; simp only [Row.shape, Prod.mk.injEq, length_eq_zero_iff] at h; obtain ⟨a, rfl, rfl, b⟩ := h; obtain ⟨_, _, rfl⟩ := two a; exact ⟨rfl, b⟩
theorem sort {β} {f : β → U} : ∀ l : List β, (l.map f).Nodup → ∃ s : List β, (s.map f).Pairwise (· < ·) ∧ s.length = l.length ∧ s ⊆ l
  | [], _ => ⟨[], .nil, rfl, Subset.refl _⟩
  | r :: l, h => by
    obtain ⟨n, h⟩ := nodup_cons.1 h; obtain ⟨s, p, q, u⟩ := sort l h
    obtain ⟨v, a, b, c⟩ := LedgerRules.RecursiveRows.RecursiveSoundness.ins r s p fun x m e => n (e ▸ mem_map_of_mem (u m))
    exact ⟨v, a, by rw [b, q]; rfl, fun x m => (c x m).elim (· ▸ .head _) fun y => .tail _ (u y)⟩
/-- S at r = 16 -/
theorem s_iff {Hs D sg x w} : LedgerRules.RecursiveRows.Signed o testCfg.P Hs sg 4 1 D 16 x w ↔ SAny D sg x w := by
  have ms : ∀ au, ({ w with auth := au } : SWit W4 U Bool).msg (val o) testCfg.P x = H 20 [x.m, ⟨w.lo, w.hi, 0, 0⟩] := fun _ => by simp only [SWit.msg, msgOf, u_eq, on2, oH (t := DomainTagNumber.msg) (by decide)]
  have e : ∀ rt h t r rs ps, R o testCfg.P Hs (quorum 16 4 1) (.s x) (.s { w with auth := ⟨[rt, h], [t], [], []⟩ :: r :: rs }) = some ps ↔ ((w.blinds.length = 4 ∧ (r :: rs).map Row.shape = replicate 16 (2, 0, 0, 4)) ∧
      (x.A = H 16 [H 13 (w.al :: w.blinds.map fun b => H 1 [w.au, b]), w.rest] ∧ w.lo ≤ x.k ∧ x.k < w.hi) ∧ w.au = H 192 [⟨t, 1, 4, 0⟩, rt, h] ∧ (r.under (val o) rt).2.ok ∧ allOk (rise (val o) t rt 1 (r.place (val o)) rs)) ∧
      (r :: rs).map (fun r => (r.key (val o), H 20 [x.m, ⟨w.lo, w.hi, 0, 0⟩])) = ps := fun rt h t r rs ps => by
    have ow : owOf (val o) w.au = fun b => H 1 [w.au, b] := funext fun b => oH (by decide) _
    rw [R_s, Option.ite_none_right_eq_some, off, if_neg Bool.false_ne_true, Option.some.injEq, SIn.ports, ms, S, ok_app]
    simp only [SIn.shape, quorum, quorumMet, Row.key, auOf, cellOf, rkOf, map_u, ow, Par.ok, off, all_cons, all_nil, Chk.ok, ott, Bool.false_or, Bool.not_true, Bool.and_true, allOk, all_eq_true,
      Bool.and_eq_true, beq_iff_eq, ole, olt, ocN, opk, headD_cons, oH, DomainTagNumber.A, DomainTagNumber.rk, DomainTagNumber.au, Nat.reduceLT, true_or, or_true, decide_eq_true_eq, map_cons (a := (⟨[rt, h], [t], [], []⟩ : Row W4 U Bool)), cons.injEq, ports, tail_cons, show UInt64.ofNat 4 = 4 from rfl, show testCfg.P.C = 4 from rfl,
      show (⟨[rt, h], [t], [], []⟩ : Row W4 U Bool).shape = (2, 1, 0, 0) from rfl, true_and]
  constructor
  · rintro ⟨⟨_, _, _, _⟩, rs, ps, h, g, c1, c2⟩
    have z := (Option.ite_none_right_eq_some.1 h).1
    simp only [Bool.and_eq_true, beq_iff_eq, quorum, map_cons, cons.injEq, Row.shape, Prod.mk.injEq, length_eq_zero_iff, length_eq_one_iff] at z
    obtain ⟨⟨-, ⟨a, ⟨t, rfl⟩, rfl, rfl⟩, n⟩, -⟩ := z; obtain ⟨rt, hh, rfl⟩ := two a
    obtain _ | ⟨r, rs⟩ := rs; cases n
    obtain ⟨⟨⟨z1, z2⟩, ⟨a1, a2⟩, a3, a4, a5⟩, rfl⟩ := (e ..).1 h
    obtain ⟨n, z2⟩ := eq_replicate_iff.1 z2; rw [length_map, length_cons] at n; rw [forall_mem_map] at z2 g
    obtain ⟨s, b1, b2, b3, b4⟩ := rise_ok t rt rs 1 _ (by omega) a5
    refine ⟨⟨z1, a1⟩, a2, t, rt, hh, (r :: s).map fun r => (r.ws.headD .z, r.ws.getD 1 .z, r.path), a3, by rwa [opk] at c1, nofun, by simp; omega, ?_, forall_mem_map.2 fun v m => ?_⟩
    · rw [map_map]; exact Pairwise.imp (S := (· ≠ ·)) (fun h (e : _ = _) => UInt64.lt_irrefl _ (e ▸ h)) b3
    have m := cons_subset_cons r b1 m; have q := isRow (z2 v m)
    exact ⟨q.2, under.1 (q.1 ▸ (mem_cons.1 m).elim (· ▸ a4) (b4 v)), oz (o := o) ▸ g v m, rowC_eq (o := o) _ ▸ q.1 ▸ fun _ y => c2 (mem_flatMap.2 ⟨v, m, by simpa [LedgerRules.Safe.rowC] using y⟩)⟩
  · rintro ⟨⟨z1, a1⟩, a2, t, rt, hh, l, a3, c1, ne, b2, b3, b4⟩
    obtain ⟨s, p, n, u⟩ := sort l b3
    have sh : ∀ v ∈ s, (row v).shape = (2, 0, 0, 4) := fun v m => congrArg (2, 0, 0, ·) (b4 v (u m)).1
    have few := LedgerRules.RecursiveRows.few (N := 2 ^ 4) _ 0 p (forall_mem_map.2 fun v m => ⟨Nat.zero_le _, (LedgerRules.RecursiveRows.place_lt (o := o) (by decide) (sh v m)).2⟩) (Nat.zero_le _)
    obtain _ | ⟨y, s⟩ := s; exact (ne (length_eq_zero_iff.1 n.symm)).elim
    rw [length_map, length_cons] at few; rw [length_cons] at n
    have q : ∀ v ∈ row y :: (s.map row ++ replicate (15 - s.length) (row y)), ∃ m ∈ y :: s, v = row m := fun v m => by simp only [mem_cons, mem_append, mem_replicate, mem_map] at m ⊢; grind
    refine ⟨_, _, _, (e rt hh t (row y) (s.map row ++ replicate (15 - s.length) (row y)) _).2 ⟨⟨⟨z1, eq_replicate_iff.2 ⟨by simp; omega, forall_mem_map.2 fun v m => ?_⟩⟩, ⟨a1, a2⟩, a3, under.2 (b4 _ (u (.head _))).2.1,
      LedgerRules.RecursiveRows.rise_ex _ 1 _ (by simp; omega) (by simp; omega) (fun v m => ?_) ?_⟩, rfl⟩, forall_mem_map.2 fun v m => ?_, by rwa [opk], fun _ z => ?_⟩
    · obtain ⟨_, a, rfl⟩ := q v m; exact sh _ a
    · obtain ⟨m, a, rfl⟩ := q v (.tail _ m); exact under.2 (b4 _ (u a)).2.1
    · rw [take_append_of_le_length (by simp; omega), ← map_take, map_map]; exact p.sublist ((((take_sublist _ s).map _)).cons_cons _)
    · obtain ⟨m, a, rfl⟩ := q v m; exact (b4 _ (u a)).2.2.1
    · obtain ⟨v, m, z⟩ := mem_flatMap.1 z; obtain ⟨i, a, rfl⟩ := q v m; exact (b4 _ (u a)).2.2.2 (rowC_eq (o := o) i ▸ mem_flatMap.2 ⟨_, .head _, z⟩)
theorem SAny.mono {D E sg x w} (h : SAny D sg x w) (s : D ⊆ E) : SAny E sg x w :=
  ⟨h.S1, h.S2, let ⟨t, r, v, l, a, b, c, d, e, f⟩ := h.S3; ⟨t, r, v, l, a, s b, c, d, e, fun m p => let ⟨i, j, k, n⟩ := f m p; ⟨i, j, k, n.trans s⟩⟩⟩
/-! Words. -/
theorem pairs_eq : ∀ l, LedgerRules.RecursiveRows.level o false true l [] = ((pairs l).1, [], (pairs l).2)
  | a :: b :: r => by simp only [LedgerRules.RecursiveRows.level, tail_nil, pairs_eq r, pairs, headD_nil, if_true, LedgerRules.RecursiveRows.sn, hH (o := o) (t := LedgerRules.RecursiveRows.tsn) (by decide)]
  | [_] | [] => rfl
theorem join_eq : ∀ n l, LedgerRules.RecursiveRows.tree o false true n l [] = join n l
  | n + 1, a :: b :: r => by simp only [LedgerRules.RecursiveRows.tree, pairs_eq, join_eq n, join]
  | 0, _ | _ + 1, [] | _ + 1, [_] => by simp only [LedgerRules.RecursiveRows.tree, join, zo]
theorem chain_eq : ∀ (l : List W4) y, LedgerRules.RecursiveRows.chain o y (l.map (·, true)) = chain y l
  | [], _ => rfl
  | x :: r, y => by simp only [map_cons, LedgerRules.RecursiveRows.chain, if_true, chain_eq r, chain, LedgerRules.RecursiveRows.ls, hH (o := o) (t := LedgerRules.RecursiveRows.tls) (by decide)]
theorem word_eq (b) : LedgerRules.RecursiveRows.full o false ((opens b).map hv) = word b := by rw [LedgerRules.RecursiveRows.full, join_eq, length_map, word]
theorem top_eq : ∀ l : List W4, l.length ≤ 4095 → (LedgerRules.RecursiveRows.parts o 4094 [l]).1 = (top l).1
  | [], _ => zo
  | [_], _ => rfl
  | a :: b :: r, h => by
    have : LedgerRules.RecursiveRows.chunks 4094 (r.length + 1 + 1) (a :: b :: r) = [a :: b :: r] := by rw [LedgerRules.RecursiveRows.chunks, take_of_length_le h, drop_of_length_le h]; rfl
    simp only [LedgerRules.RecursiveRows.parts, LedgerRules.RecursiveRows.canon, this, map_cons, map_nil, LedgerRules.RecursiveRows.full, length_cons, length_nil, LedgerRules.RecursiveRows.tree, headD_cons, LedgerRules.RecursiveRows.list, top, ← chain_eq (o := o), zo]
theorem top_op {D} : ∀ l : List W4, (top l).2 ⊆ D → ∀ x ∈ l, LedgerRules.RecursiveRows.Below o D x (top l).1
  | [], _ => nofun
  | [_], _ => forall_mem_singleton.2 .refl
  | a :: b :: r, s => fun x m => by simp only [top, ← chain_eq (o := o)] at s ⊢; exact LedgerRules.RecursiveRows.chain_op _ _ s x (.tail _ m)
theorem root_eq {t} (h : t < 64) : ∀ d l, LedgerRules.ChainCircuits.root o t d l = root t d l
  | 0, [] | _ + 1, [] => zo
  | 0, _ :: _ => rfl
  | d + 1, _ :: _ => by simp only [LedgerRules.ChainCircuits.root, root, root_eq h d, hH (o := o) (.inl h)]
/-- the facts of a body are its cells -/
theorem cells_eq (n : o.num = numW) (b : Body W4) (a) : b.facts o testCfg.P a = (cells a b).flatMap fun c => [.v c.1, .s c.2] := by
  have m : b.m o testCfg.P = txid b.toHd := by
    simp only [Hd.m, txid, memoRoot, LedgerRules.ChainCircuits.tree, tree, u_eq, uN_eq, opk, on2, n, root_eq (o := o) (t := DomainTagNumber.tm) (by decide), root_eq (o := o) (t := DomainTagNumber.ta) (by decide), hH (o := o) (t := DomainTagNumber.m) (by decide), funext (hH (o := o) (t := DomainTagNumber.mm) (by decide))]
  simp only [Body.facts, off, Bool.false_eq_true, if_false, cells, flatMap_map, Body.vpub, Hd.spub, Hd.prev, Hd.u, m, zo, n, hH (o := o) (t := DomainTagNumber.u) (by decide), show testCfg.P.C = 4 from rfl, cons_append, nil_append]
  congr 1; funext j; congr 4; funext i; cases b.pairs[j * 4 + i]? <;> rfl
open LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness in
/-- a derivation of the root gives each cell its V, at an anchor below a, and its S -/
theorem held {sg lk rr D s a} {l : List (StStep W4)} (nj : LedgerRules.ChainCircuits.NumInj o) (nc : NC o.H (zero o) D) (k : RecursiveSoundness.valid o testCfg.P (CachedHistory.outQuad testCfg.P true 13 8) sg 4 1 lk rr l) (q : ∀ s ∈ l, s.calls o 4 1 ⊆ D) (f : ∀ y w, .baseStep (.s y w) ∉ l)
    (u : (stamp s a).2 ⊆ D) (e : (stamp s a).1 ∈ l.map (·.root o)) : let us := l.flatMap (·.base); ∀ c ∈ s.flatten, c.1.g.length = 4 →
    (∃ b w, let x := { c.1 with anc := b }; .v x w ∈ us ∧ Lifted (lifts us) a b ∧ VOut x w (H 27 [hv (dC x), b]) ∧ Picks x w) ∧ ∃ w, .s c.2 w ∈ us ∧ SAny D sg c.2 w := fun y m g => by
  have c : LedgerRules.RecursiveRows.Cx o testCfg.P _ box _ D := ⟨off, nc, fun _ m _ z => let ⟨u, i, j⟩ := mem_flatMap.1 m; q u i (mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)), leaf_v k⟩
  simp only [stamp, cons_subset, append_subset] at u e; rw [← hH (o := o) (by decide)] at e
  have t := RecursiveSoundness.Tru.read c u.1.1 (RecursiveSoundness.truth (r := 16) c (by decide) nj (by decide) l (fun u i => ⟨fun _ j => mem_flatMap.2 ⟨u, i, j⟩, (append_subset.1 (q u i)).1⟩) (fun y w z => (f y w z).elim) k _ e)
  obtain ⟨b, i, j⟩ := mem_flatten.1 m
  have v := append_subset.1 fun _ z => u.2 (mem_flatMap.2 ⟨b, i, z⟩)
  have t := t.down c (top_op _ u.1.2 _ (mem_map_of_mem i)); rw [← word_eq (o := o)] at t v
  have t := fun z (p : z ∈ [dC y.1, fC y.2]) h => have p := mem_flatMap.2 ⟨y, j, p⟩; (t.down c (full_op _ v.1 _ (mem_map_of_mem p))).read c (v.2 p) (hH h _).symm
  constructor
  · obtain ⟨x, w, ls, p, r, z, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := t _ (.head _) (.inl (by decide : 25 < 64)) <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : 25 ∉ _)
    rw [← dC_eq (o := o)] at e
    have := (words_inj nj (x := { y.1 with anc := x.anc }) (x' := x) (k := 0) (by rw [g]; decide) rfl (Prod.mk.inj e).2).1
    rw [← this] at p; exact ⟨x.anc, w, p, lift_iff.1 ⟨ls, r, z⟩, v_iff.1 (c.lv p)⟩
  · obtain ⟨x, w, ls, p, r, z, e⟩ | ⟨x, w, p, z, e⟩ | ⟨_ | _, _, _, -, -, e⟩ | ⟨e, -⟩ := t _ (.tail _ (.head _)) (.inl (by decide : 26 < 64)) <;> first | cases (Prod.mk.inj e).1 | exact absurd e (by decide : 26 ∉ _)
    rw [← fC_eq (o := o)] at e; exact ⟨w, ds_inj nj e ▸ p, ds_inj nj e ▸ s_iff.1 z⟩
#print axioms v_iff
#print axioms s_iff
#print axioms lift_iff
#print axioms cells_eq
#print axioms held
end PlainRecursion
