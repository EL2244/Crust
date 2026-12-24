import TowerChecks.PlainStatements
import LedgerRules.HistoryBehindPort
import LedgerRules.ConfigurationDials
import LedgerRules.QuadSlotEvidence
/-! The model's checks give the plain statements. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Kit
open LedgerRules.ChainCircuits
/-- the parameters at which the tests run: r = 16 -/
def testCfg : CompiledCircuits.Cfg := { net := 1, C := 4, lgE := 12, L := 0, lag := 511, dI := 25, room := 65536, dH := 32, maxN := 4095, pid := 0, branch := 1, one := 1, D := 0, pend := 0, own := 0, win := 2, age := 0, dv := 3, two := 0, K := 16384, dQuad := 13, m := 8, ts := 1, r := 16, d := 4, sc := 3 }
abbrev testOps : LedgerRules.Ops W4 := opsQuadK 1 chid chid QuadByteHash.p12
theorem chid_eq : testCfg.chid = chid := (rfl)
theorem okP : testCfg.P.Ok := testCfg.ok_P (by decide)
/-- all that the proofs use of the byte instance (kept abstract, so that no hash is unfolded) -/
class Like (o : LedgerRules.Ops W4) : Prop where
  h : ∀ {t}, t < 64 ∨ 68 < t → ∀ xs, o.H t xs = H t xs
  pk : ∀ a b c d, (val o).pk a b c d = ⟨a, b, c, d⟩
  wi : WiredQuad o chid QuadByteHash.p12 finB
  ka : ∀ k, kaOf (val o) true k = kaB 1 chid k
  sp : Split o testCfg.P true
instance : Like testOps := ⟨fun h xs => opsQuad_other _ _ _ _ h xs, pk_eq 1 chid, opsQuad_wired 1 chid chid QuadByteHash.p12, opsQuad_ka 1 chid chid QuadByteHash.p12, opsQuad_split 1 chid chid QuadByteHash.p12 okP⟩
variable {o : LedgerRules.Ops W4} [Like o]
set_option linter.unusedSectionVars false
theorem oH {t} (h : t < 64 ∨ 68 < t) (xs) : (val o).H t xs = H t xs := Like.h h xs
theorem opk (a b c d) : (val o).pk a b c d = ⟨a, b, c, d⟩ := Like.pk a b c d
theorem oclimb {t} (h : t < 64 ∨ 68 < t) (x p) : (val o).climb t x p = climb t x p := by
  unfold Alg.climb climb; congr 1; funext c s; exact oH h _
theorem oHb {s t} (h : s < 64 ∧ t < 64) (b xs) : (val o).Hb b s t xs = H (if b then s else t) xs := oH (t := if b then s else t) (by split <;> omega) xs
theorem off (c) : testCfg.P.off c = false := (rfl)
theorem vt : testCfg.P.vt = .empty := (rfl)
theorem ole (a b : U) : ((val o).le a b = true) = (a ≤ b) := by simp [val, Alg.le]
theorem olt (a b : U) : (val o).lt a b = decide (a < b) := (rfl)
theorem ocN (a : U) : (val o).cN a = a := (rfl)
theorem ocB (a) : (val o).cB a = a := (rfl)
theorem ott : (val o).tt = true := (rfl)
theorem obits (l) : (val o).bits l = bits l := (rfl)
theorem on2 (a b) : (val o).n2 a b = ⟨a, b, 0, 0⟩ := opk ..
theorem on1 (a) : (val o).n a = num a := opk ..
theorem oz : (val o).z = .z := opk ..
theorem osel (b x y) : (val o).sel b x y = if b then x else y := (rfl)
theorem oselN (b x y) : (val o).selN b x y = if b then x else y := (rfl)
theorem oand (a b) : (val o).and a b = (a && b) := (rfl)
theorem oor (a b) : (val o).or a b = (a || b) := (rfl)
theorem onot (a) : (val o).not a = !a := (rfl)
theorem oadd (a b) : (val o).add a b = a + b := (rfl)
theorem osub (a b) : (val o).sub a b = a - b := (rfl)
theorem u_eq (c x) : u (val o) testCfg.P c x = x := (rfl)
theorem uN_eq (c x) : uN (val o) testCfg.P c x = x := (rfl)
theorem map_u (c) (l : List W4) : l.map (u (val o) testCfg.P c) = l := List.map_id l
theorem wi : WiredQuad o chid QuadByteHash.p12 finB := Like.wi
theorem oka (k) : kaOf (val o) true k = kaB 1 chid k := Like.ka k
theorem osp : Split o testCfg.P true := Like.sp
attribute [local irreducible] H chid QuadByteHash.p12 ByteBridge.hash ByteBridge.cmp kaB finB opsQuadK
theorem two {α} : ∀ {l : List α}, l.length = 2 → ∃ a b, l = [a, b] | [_, _], _ => ⟨_, _, rfl⟩
abbrev cut := CompiledCircuits.cutQuad testCfg.P false true 13 8 16384
section
variable (ρ : W4) (p : Ps) (e : U)
theorem isV : p.isV (val o) testCfg.P = false := (rfl)
theorem py : p.y (val o) testCfg.P ρ = if p.sp then H 3 [p.o, H 2 [p.x]] else H 9 [ρ, p.x] := by
  simp only [Pos.y, oHb (s := DomainTagNumber.pk) (t := DomainTagNumber.pad) (by decide), osel, u_eq, oH (t := DomainTagNumber.nk) (by decide)]; cases p.sp <;> simp only [if_true, if_false, Bool.false_eq_true]
theorem ppsi : p.psi (val o) testCfg.P ρ = psi ρ p := by simp only [Pos.psi, psi, py, osel, u_eq]; cases p.sp <;> simp only [if_true, if_false, Bool.false_eq_true]
theorem pcm : p.cm (val o) testCfg.P ρ = cm ρ p := by
  simp only [Pos.cm, cm, cmOf, Pos.k, kOf, ppsi, py, osel, on1, oH (t := DomainTagNumber.cm) (by decide), oH (t := DomainTagNumber.k) (by decide)]; cases p.sp <;> simp only [if_true, if_false, Bool.false_eq_true]
theorem pmk : p.mkk (val o) testCfg.P = mk p := oH (by decide) _
theorem pkey : p.key (val o) testCfg.P e = (p.sp, mk p, birth p) := by
  simp only [Pos.key, isV, oor, oand, osel, oselN, pmk, Bool.false_and, Bool.or_false, Bool.false_eq_true, if_false]; rfl
theorem pnf (k j) : cut.out.Nf (val o) k j = nf k j := by show nfOf testCfg.P (val o) k j = _; simp only [nfOf, oz, on1, uN_eq]; exact oH (by decide) _
theorem pa : p.a (val o) testCfg.P ρ = H (if p.sp then 10 else 11) [p.z, cm ρ p] := by
  simp only [Pos.a, isV, osel, Bool.false_eq_true, if_false, desc, off, u_eq, pcm]; exact oHb (by decide) ..
theorem pleaf : p.leaf (val o) testCfg.P ρ e = (p.sp, cm ρ p) := by simp only [Pos.leaf, isV, oor, oand, osel, pcm, Bool.false_and, Bool.or_false, Bool.false_eq_true, if_false]
theorem lcell (l : Link W4 U Bool) : l.cell (val o) testCfg.P = cell l.rk l.b l.rho l.s l.owed l.x1 := by
  simp only [Link.cell, cellOf, Link.rest, u_eq, uN_eq, opk, obits, ocN, oH (t := DomainTagNumber.A) (by decide), oH (t := DomainTagNumber.L) (by decide)]; rfl
end
theorem rw_eq (r : Row W4 U Bool) (i) : r.w (val o) i = r.ws.getD i .z := by rw [Row.w, oz]
theorem v_plain {x w} (s : VIn.shape testCfg.P cut.out (x, w) = true) (h : testCfg.P.ok (V (val o) testCfg.P cut.out x w) = true) : VOut x w (itemV (val o) x) := by
  simp only [VIn.shape, VWit.shape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at s
  obtain ⟨s1, ⟨s2, s3⟩, s4⟩ := s
  have hl : w.hist.length = 12 := by have := congrArg List.length s4; rw [List.length_map] at this; exact this
  rw [V, ok_app, ok_app, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  have cl : w.clr (val o) x = clear x w := rfl
  simp only [Par.ok, off, List.all_cons, List.all_nil, Chk.ok, ott, Bool.false_or, Bool.not_true, Bool.and_true, Bool.and_eq_true, beq_iff_eq, ole, lcell, cl, ancOf, cmOf, u_eq, uN_eq, on1, ocN, onot, osub,
    oH (t := DomainTagNumber.an) (by decide), oH (t := DomainTagNumber.r) (by decide), oH (t := DomainTagNumber.cm) (by decide), Bool.or_eq_true, Bool.not_eq_true', imp_or, Bool.not_not] at a
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := a
  simp only [Par.ok, off, List.all_flatMap, Pos.cks, vt, Virt.empty, List.map_nil, List.append_nil, List.all_cons, List.all_nil, Chk.ok, ott, Bool.false_or, Bool.not_true, Bool.and_true, Bool.and_eq_true, beq_iff_eq, ole, List.all_eq_true,
    Pos.g0, Pos.g1, pkey, pleaf, pcm, pnf, isV, osel, oand, Pos.clr, Alg.inc, oadd, ocN, py, oclimb (t := DomainTagNumber.nd) (by decide), Bool.or_eq_true, Bool.not_eq_true', imp_or, Bool.false_eq_true, if_false] at b
  refine ⟨?_, ⟨s1, s2, fun p m => (s3 p m).1⟩, ⟨a1, a2⟩, a3, ?_, ⟨a5, a6, fun z => a7.resolve_left (by simp [z]), a8, fun z => ⟨a9 z, a10 z⟩, fun q m t u v => (b q m).2.2.2.2.1 ⟨t, u, v⟩⟩, ⟨a11, a14, a13, a12, a15, fun q m => (b q m).1⟩,
    fun q m t => ?_, fun q m t u => (b q m).2.2.2.1 ⟨t, u⟩, fun q m t u v => ?_⟩
  · simp only [itemV, VPub.words, VPub.on, opk, obits, ocN, on1, oH (t := DomainTagNumber.it) (by decide), oH (t := DomainTagNumber.DV) (by decide)]
  · rw [a4]; simp only [VWit.link, rkOf, map_u, cl, feeDesc, u_eq, uN_eq, on2, oz, pa, osel, oselN, oadd, osub, oand, oor, onot, ocN, oH (t := DomainTagNumber.rk) (by decide), oH (t := DomainTagNumber.B) (by decide), oH (t := DomainTagNumber.f) (by decide), acts, sum, qs, VPub.on]
  · have := b q m
    refine Prod.ext ((this.2.1 t).trans ?_) ((this.2.2.1 t).trans ?_) <;> cases z : q.2.sp <;> simp only [psi, z, if_true, if_false, Bool.false_eq_true]
  · change testCfg.P.ok (outerQuad (val o) false true w.e (w.hist.take 8) (List.zip _ (w.hist.drop 8))) = true at c
    simp only [outerQuad, lo0, oka, pkey, ole, olt, oand, Par.ok, off, Bool.false_or, List.all_flatMap, List.all_cons, List.all_nil, Chk.ok, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      List.all_eq_true, imp_or, anyB_eq, List.mem_map, if_true, Bool.false_eq_true, if_false, decide_eq_true_eq] at c
    obtain ⟨i, hi⟩ := List.getElem?_of_mem m
    have il : i < 4 := by have := (List.getElem?_eq_some_iff.1 hi).1; simp only [qs, List.length_zip, List.length_map, s1, s2] at this; exact this
    have := c (((q.1 && q.2.sp), mk q.2, birth q.2), _) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨by rw [List.getElem?_map]; exact congrArg _ hi, List.getElem?_eq_getElem (i := i) (by simp; omega)⟩))
    obtain ⟨y, my, z⟩ := this.1 ⟨by simp [t, u], v⟩
    obtain ⟨u1, u2, u3⟩ := this.2 y my
    obtain ⟨r, j⟩ := y
    have g := List.mem_zipIdx_iff_getElem?.1 my
    have jl : j < 8 := by have := (List.getElem?_eq_some_iff.1 g).1; simp only [List.length_take] at this; omega
    rw [List.getElem?_take_of_lt jl] at g
    refine ⟨j, jl, _, u3 z, ?_⟩
    simp only [port, List.getD_eq_getElem?_getD (l := w.hist), g, Option.getD_some]
    exact Prod.ext (u1 z) (Prod.ext ((rw_eq r 0).symm.trans (u2 z)) (.refl (r.ns.getD 0 0)))
/-- a row of the model as a read -/
def rd (r : Row W4 U Bool) : Rd := ⟨r.ws.getD 0 .z, r.ws.getD 61 .z, r.ns.getD 1 0, r.ns.getD 0 0, r.ns.getD 2 0, fun l i => r.ws.getD (4 * l + 1 + i) .z⟩
theorem rq (r : Row W4 U Bool) (l) : r.q (val o) l = [(rd r).q l 0, (rd r).q l 1, (rd r).q l 2, (rd r).q l 3] := by simp only [Row.q, rw_eq]; rfl
theorem rd_ok {r c} (a : r.Wid o) (b : r.OkLink o 13 (finOf (val o) testCfg.P true (r.ka (val o) 13) (r.n (val o) 1)) c) (p : r.Pass o 13) : (rd r).Ok c := by
  refine ⟨?_, a, fun l h => ?_, ?_⟩
  · rw [b.link, wi.link, rq, rw_eq]; rfl
  · cases z : r.pass (val o) 13 l
    · have := b.up l h z
      rw [tagQuad, wi.tree, rq] at this
      refine .inl ?_
      rw [node, this]; simp only [Row.pick, osel, rw_eq]
      split <;> split
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · have := p l h z
      rw [rq, rq] at this; simp only [List.cons.injEq, and_true] at this
      refine .inr ⟨Nat.pos_of_ne_zero fun e => (by subst e; cases z), funext fun i => ?_⟩
      match i with | 0 => exact this.1 | 1 => exact this.2.1 | 2 => exact this.2.2.1 | 3 => exact this.2.2.2
  · have lo := b.lo; have hi := b.hi
    rw [wi.lt, W4.lt_iff, decide_eq_true_eq, wi.fin, Row.ka, rw_eq] at lo hi
    simp only [Row.gap, osel, rw_eq] at lo hi
    split at lo
    · rw [if_pos ‹_›] at hi; exact ⟨2, lo, hi⟩
    · rw [if_neg ‹_›] at hi; split at lo
      · rw [if_pos ‹_›] at hi; exact ⟨1, lo, hi⟩
      · rw [if_neg ‹_›] at hi; exact ⟨0, lo, hi⟩
theorem runs {all hr} : ∀ (rs : List (Row W4 U Bool)) lv pv k, (∀ r ∈ rs, rd r ∈ all ∧ r.Wid o) → (lv = true → ∃ u, Run all hr k u ∧ u.prev = pv) →
    testCfg.P.ok (runsQuad (val o) testCfg.P true 13 hr lv pv k rs) = true → ∀ r ∈ rs, r.b (val o) 0 = true → Run all hr (r.ka (val o) 13) (rd r)
  | [], _, _, _, _, _, _ => nofun
  | r :: rs, lv, pv, k, m, i, ok => by
    obtain ⟨a, b, c⟩ := (runsQuad_cons o true 13 okP ..).1 ok
    obtain ⟨b1, b2⟩ := (rowQuad_ok o true 13 okP ..).1 b
    obtain ⟨m, n⟩ := List.forall_mem_cons.1 m
    have me : r.b (val o) 0 = true → Run all hr (r.ka (val o) 13) (rd r) := fun t => by
      have b1 := rd_ok m.2 (b1 t) b2
      cases g : r.go (val o) 13 <;> rw [g] at b1
      · exact .first m.1 (rw_eq r _).symm b1
      · obtain ⟨u, v, rfl⟩ := i (a g).1
        exact .next ((a g).2 ▸ v) m.1 (rw_eq r _).symm b1
    exact List.forall_mem_cons.2 ⟨me, runs rs _ _ _ n (fun t => ⟨_, me t, (rw_eq r _).symm⟩) c⟩
theorem h_plain {hr ports rs} (h : testCfg.P.ok (innerQuad (val o) testCfg.P true 13 hr ports rs) = true) :
    ∀ y ∈ ports.zipIdx, y.1.b (val o) 0 = true → ∃ r, Run (rs.map rd) hr (y.1.w (val o) 0) r ∧ r.lo = y.1.n (val o) 0 := fun y m t => by
  obtain ⟨a, b⟩ := (innerQuad_iff o true 13 okP ..).1 h
  obtain ⟨r, mr, e⟩ := (b y m).1 t
  obtain ⟨u, v, w⟩ := (b y m).2 r mr e
  exact ⟨_, v ▸ runs rs false _ _ (fun r m => ⟨List.mem_map_of_mem m, a.1 r m⟩) nofun a.2 r mr u, w⟩
/-- the key of a port finishes to the nullifier -/
theorem fin_nf (k e) : finB (kaB 1 chid k) e = nf k e := by
  have := osp (o := testOps) k e
  rw [wi.fin, oka] at this; exact this.trans (pnf k e)
/-- the history clause of the transaction statement in full: each spend born before e has a run of reads from the anchor's history root down to its birth epoch -/
theorem joined {x w y X rs} (v : VOut x w y) (s : Shows w X) (r : Reads rs X) :
    ∀ q ∈ qs x w, q.1 → q.2.sp → birth q.2 < w.e → ∃ u, Run rs w.hr (kaB 1 chid (mk q.2)) u ∧ u.lo ≤ birth q.2 := fun q m a b c => by
  obtain ⟨j, l, lo, d, e⟩ := v.V8 q m a b c
  have := s.2 j l; rw [e] at this; simp only [Prod.mk.injEq] at this
  obtain ⟨u, f, g⟩ := r j l this.1
  exact ⟨u, s.1 ▸ this.2.1 ▸ f, (g.trans this.2.2) ▸ d⟩
end Kit
