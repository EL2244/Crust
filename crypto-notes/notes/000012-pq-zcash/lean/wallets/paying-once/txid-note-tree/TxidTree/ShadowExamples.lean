import TxidTree.ShadowLedger
import LedgerRules.SafeNonVacuity
/-! Non-vacuity of the shadow theorem on a story (hash with collisions, lag 1; spends of an output and of a fee change two epochs back; idle blocks). -/
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree List Fam
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (I : Bool) (dB : Nat) (bs : List (List (TxidNoteTree.Mem W))) (g : W → W) (pick : W → W → NP W)
def toT (z : WB W) : WB W := { z with vw := fun k => { z.vw k with rt := g (z.vw k).rt } }
def preC (c : List (List (TxidNoteTree.Mem W))) : List (Call W) := (if I then (rc (sp o) P.dH (c.map (blkS o P dB))).filter (· != (DomainTagNumber.nd, [zero o, zero o])) else rc o P.dH (c.map (blkR o P dB))) ++
  (range (lvOf o c).length).flatMap fun h => (range ((lvOf o c).getD h []).length).flatMap fun i =>
    climbC o DomainTagNumber.nd (((lvOf o c).getD h []).getD i (zero o)) (AppendTrees.path2 (nd o DomainTagNumber.nd) (zero o) P.dH P.dI (lvOf o c) h i)
def blkC (b : List (TxidNoteTree.Mem W)) : List (Call W) := (if I then (rc (sp o) dB (b.map (Mem.word o P))).filter (· != (DomainTagNumber.nd, [zero o, zero o])) else rc o dB (b.map (Mem.word o P))) ++ b.flatMap (Mem.calls o P)
def witT (z : WB W) : List (Call W) := (range z.c).flatMap fun k => let w := z.vw k; ancC o w.e (g w.rt) w.hr w.sp ::
  (w.pos.filter (·.sp)).flatMap fun p => (pick (g w.rt) (p.cm (val o) P w.rho)).callsB o (p.cm (val o) P w.rho)
def xtraT (Z : List (WB W)) : List (Call W) := (range (bs.length + 1)).flatMap (fun n => preC o P I dB (bs.take n)) ++ bs.flatMap (blkC o P I dB) ++ Z.flatMap (witT o P g pick)
def typedOk (z : WB W) : Bool := (range z.c).all fun k => let w := z.vw k; (w.pos.filter (·.sp)).all fun p => let n := pick (g w.rt) (p.cm (val o) P w.rho)
  n.okB o (dB + P.dH) (p.cm (val o) P w.rho) (g w.rt) && (n.p3.drop dB).map (·.1) == (p.path.drop P.dI).map (·.1)
variable {o P I dB bs g pick}
theorem okT {Hs Au} {N : Slot o P Hs} {Sg D vs Z} (ok : P.Ok) (H : (Fam.const (Hs := Hs) Au N ok).Ok Sg D (lvOf o bs) vs Z []) (x : xtraT o P I dB bs g pick Z ⊆ D)
    (hg : ∀ n ≤ vs.length, g (r2 o P ((lvOf o bs).take n)) = rtX o P I dB P.dH (bs.take n)) (ty : Z.all (typedOk o P dB g pick) = true)
    (mem : ∀ (h : Nat) (b : List (TxidNoteTree.Mem W)), bs[h]? = some b → ∀ y ∈ b, y = .mints [] ∨ ∃ l, y = .stamp l ∧ ∀ u ∈ l, ∃ z ∈ Z, z.t = h ∧ z.b = u)
    (len : bs.length ≤ 2^P.dH) (room : ∀ l ∈ lvOf o bs, l.length ≤ 2^P.dI) (nl : P.vt = .empty) : OkT (Fam.const Au N ok) Sg D I dB bs vs (Z.map (toT g)) [] := by
  simp only [xtraT, append_subset] at x
  have pre : ∀ n, preC o P I dB (bs.take n) ⊆ D := fun n y m => x.1.1 (mem_flatMap.2 ⟨min n bs.length, mem_range.2 (by omega), by rwa [← take_eq_take_min]⟩)
  have sub : ∀ {l : List (Call W)}, l.filter (· != (DomainTagNumber.nd, [zero o, zero o])) ⊆ D → Sub o l D := fun h c m => by
    by_cases e : c = (DomainTagNumber.nd, [zero o, zero o]); exact .inl e; exact .inr (h (mem_filter.2 ⟨m, by simpa using e⟩))
  have bl : ∀ b ∈ bs, blkC o P I dB b ⊆ D := fun b mb y m => x.1.2 (mem_flatMap.2 ⟨b, mb, m⟩)
  refine ⟨fun z m => ?_, H.run, by rw [H.actsT, flatMap_map]; rfl, fun h b q y my => ?_, nofun, .nil, pairwise_map.2 H.sorted, pairwise_map.2 H.coins, fun z m => ?_,
    fun n => ?_, len, room, fun t h e r => by show (P.vt.leaf _ h e r).1 = false; rw [nl]; rfl, H.tree, fun n h i hh hi y m => ?_⟩
  · replace m := mem_map.1 m; obtain ⟨z, m, rfl⟩ := m
    obtain ⟨B, A⟩ := H.body z m
    have wt : ∀ k < z.c, ∀ y, _ → y ∈ D := fun k l y a => x.2 (mem_flatMap.2 ⟨z, m, mem_flatMap.2 ⟨k, mem_range.2 l, a⟩⟩)
    refine ⟨⟨B.count, B.nodup, B.vbal, B.short, B.hd, fun k l => ?_, B.s⟩, fun k l => ?_⟩
    · obtain ⟨v, s, c, e⟩ := B.v k l
      refine ⟨⟨v.link, v.cell, v.new1, v.newOk, v.keep, v.rho, v.clrU, v.xe, v.win, v.fee, v.cmF, fun q mq on => ?_, v.hist⟩, s, fun y my => ?_, e⟩
      · have a := v.pos q mq on
        refine ⟨⟨a.g0, a.g1, fun _ => rfl, a.clr, a.rng, a.kind⟩, fun sp => ?_⟩
        have mp : q.2 ∈ (z.vw k).pos.filter (·.sp) := mem_filter.2 ⟨(of_mem_zip mq).2, sp⟩
        have := all_eq_true.1 (all_eq_true.1 (all_eq_true.1 ty z m) k (mem_range.2 l)) _ mp
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact ⟨_, this.1, fun y a => wt k l y (.tail _ (mem_flatMap.2 ⟨_, mp, a⟩)), this.2⟩
      · cases my with | head => exact wt k l _ (.head _) | tail _ a => exact c (.tail _ a)
    · obtain ⟨n, a1, a2, a3, rt, a4⟩ := A k l
      exact ⟨n, a1, a2, a3, (congrArg g rt).trans (hg n a2), a4, by have := (B.v k l).2.2.1 (.head _); rw [rt] at this; exact this⟩
  · obtain rfl | ⟨l, rfl, a⟩ := mem h b q y my; nofun
    exact fun u mu => let ⟨z, m, e⟩ := a u mu; ⟨_, mem_map_of_mem m, e⟩
  · replace m := mem_map.1 m; obtain ⟨z, m, rfl⟩ := m; exact H.file z m
  · cases I
    · exact append_subset.2 ⟨fun y m => pre n (mem_append_left _ m), fun y m => let ⟨b, mb, m⟩ := mem_flatMap.1 m; bl b (mem_of_mem_take mb) m⟩
    · exact ⟨sub fun y m => pre n (mem_append_left _ m), fun b mb => sub fun y m => bl b (mem_of_mem_take mb) (mem_append_left _ m),
        fun b mb y my c m => bl b (mem_of_mem_take mb) (mem_append_right _ (mem_flatMap.2 ⟨y, my, m⟩))⟩
  · rw [show (lvOf o bs).take n = lvOf o (bs.take n) from (map_take ..).symm] at hh hi m
    exact pre n (mem_append_right _ (mem_flatMap.2 ⟨h, mem_range.2 hh, mem_flatMap.2 ⟨i, mem_range.2 hi, m⟩⟩))
end
namespace Demo
section
variable {W : Type} [DecidableEq W] {k : Kit W}
theorem cok {s : Scn W} {B} {t : BT W} (b : bareOk k s = true) (n : t.ok k (calls k B s) = true) : Cx k.o k.P (calls k B s) ∧
    COk box (NS k) (· ∈ s.log) (calls k B s) (ChainCircuits.leaves k.o k.P s.ch) (views k.o k.P s.ch) (mkZ k.o k.P s.wb) := by
  obtain ⟨⟨st, ch⟩, u, t, v⟩ := bareOk_iff b
  have c : Cx k.o k.P (calls k B s) := ⟨BT.nc n, k.num, k.ok⟩
  have wd : ∀ f ∈ s.X.map (·.1), Wd box (NS k) (· ∈ s.log) (calls k B s) (lk s.X) f := fun f m => by
    obtain ⟨x, mx, ex⟩ := mem_map.1 m
    cases q : s.X.find? (·.1 == f) with
    | none => simpa [ex] using find?_eq_none.1 q x mx
    | some y =>
      have e : y.1 = f := by simpa using find?_some q
      have my := mem_of_find?_eq_some q
      exact ⟨y.2, by simp only [lk, q]; rfl, e ▸ (t y my).1, e ▸ fun _ a => mem_append_right _ (mem_flatMap.2 ⟨y, my, a⟩), e ▸ (t y my).2⟩
  have e : s.wb.map (·.1) = s.ch := by simp [Scn.wb, Function.comp_def]
  have cD : chainC (NS k).sc s.ch ⊆ calls k B s := fun _ a => mem_append_left _ (mem_append_left _ a)
  have H := link (ls := s.wb) c (e.symm ▸ ch) (e.symm ▸ cD) (fun l m y my f mf => by
      obtain ⟨b, mb, rfl⟩ := mem_map.1 m; exact wd f (v b mb y my f mf))
    (by rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b, e]; exact u)
  rw [e] at H; exact ⟨c, H⟩
end
abbrev oo := kitL.o
abbrev PP := kitL.P
def sT : Scn Nat := (sty kitL).toScn
def bsT : List (List (TxidNoteTree.Mem Nat)) := sT.ch.reverse.map fun b => if b.isEmpty then [] else .mints [] :: b.map fun k => .stamp (k.map (·.1))
abbrev ZT := mkZ oo PP sT.wb
def dp (l : List Nat) := (2 * l.length - 1).log2
def cands (I : Bool) (c : List (List (TxidNoteTree.Mem Nat))) : List (Nat × NP Nat) := c.zipIdx.flatMap fun (b, h) => b.zipIdx.flatMap fun (y, j) => y.bodies.zipIdx.flatMap fun (x, u) =>
  let q := quads oo (x.pairs.map (·.1)); let w := wIn oo PP x; let hq := q.map (oo.H DomainTagNumber.wc); let so := if I then sp oo else oo
  let mk (kind i : Nat) : NP Nat := ⟨kind, q.getD (i / 4) [], w.getD 0 0, w.getD 1 0, 0, w.getD 3 0, w.getD 4 0, w.getD 5 0, pathOf oo DomainTagNumber.wt (dp hq) hq (i / 4),
    pathOf oo DomainTagNumber.wb (dp (y.ids oo PP)) (y.ids oo PP) u, pathOf so DomainTagNumber.nd 2 (b.map (Mem.word oo PP)) j ++ pathOf so DomainTagNumber.nd PP.dH (c.map (if I then blkS oo PP 2 else blkR oo PP 2)) h⟩
  (x.cmF, mk 1 0) :: x.pairs.zipIdx.map fun (g, i) => (g.1, mk 0 i)
deriving instance Lean.ToExpr for NP
/-- untrusted tables: base root to the typed-path root; typed paths of the spends -/
def g0 (I : Bool) : List (Nat × Nat) := (range (bsT.length + 1)).map fun n => (r2 oo PP ((lvOf oo bsT).take n), rtX oo PP I 2 PP.dH (bsT.take n))
def gTab (I : Bool) : List (Nat × Nat) := if I then eval% g0 true else eval% g0 false
def gT (I : Bool) (r : Nat) : Nat := ((gTab I).lookup r).getD 0
def p0 (I : Bool) : List ((Nat × Nat) × NP Nat) := ((range (bsT.length + 1)).flatMap fun n => (cands I (bsT.take n)).map fun y => ((rtX oo PP I 2 PP.dH (bsT.take n), y.1), y.2)).filter fun y =>
  ZT.any fun z => (range z.c).any fun k => gT I (z.vw k).rt == y.1.1 && (z.vw k).pos.any fun p => p.sp && p.cm (val oo) PP (z.vw k).rho == y.1.2
def pTab (I : Bool) : List ((Nat × Nat) × NP Nat) := if I then eval% p0 true else eval% p0 false
def pT (I : Bool) (r c : Nat) : NP Nat := ((pTab I).lookup (r, c)).getD ⟨0, [], 0, 0, 0, 0, 0, 0, [], [], []⟩
abbrev BX (I : Bool) := xtraT oo PP I 2 bsT (gT I) (pT I) ZT
abbrev DT (I : Bool) := calls kitL (BX I) sT
def tT (I : Bool) : BT Nat := if I then eval% BT.of kitL (DT true) else eval% BT.of kitL (DT false)
theorem good_T (I : Bool) : Cx oo PP (DT I) ∧ OkT (Fam.const box (NS kitL) kitL.ok) (· ∈ sT.log) (DT I) I 2 bsT (views oo PP sT.ch) (ZT.map (toT (gT I))) [] ∧
    (ZT.any fun z => (z.sps oo PP).length == 2) = true ∧ ((pTab I).any (·.2.kind == 0) && (pTab I).any (·.2.kind == 1)) = true := by
  obtain ⟨c, H⟩ := cok (k := kitL) (s := sT) (B := BX I) (t := tT I) (by decide +kernel) (by cases I <;> decide +kernel)
  have e : ChainCircuits.leaves oo PP sT.ch = lvOf oo bsT := by decide +kernel
  refine ⟨c, okT (pick := pT I) kitL.ok (e ▸ H.fam c) (fun y m => mem_append_left _ (mem_append_right _ m)) (by cases I <;> decide +kernel) (by cases I <;> decide +kernel) (fun h b q y my => ?_) (by decide +kernel) (by decide +kernel) rfl,
    by decide +kernel, by cases I <;> decide +kernel⟩
  have a : (bsT.zipIdx.all fun (b, h) => b.all fun y => y.bodies.all fun u => ZT.any fun z => z.t == h && z.b == u) = true := by decide +kernel
  have := all_eq_true.1 (all_eq_true.1 a (b, h) (mem_zipIdx_iff_getElem?.2 q)) y my
  obtain ⟨B, _, rfl⟩ := mem_map.1 (mem_of_getElem? q)
  split at my; cases my
  cases my with
  | head => exact .inl rfl
  | tail _ my => obtain ⟨k, _, rfl⟩ := mem_map.1 my; exact .inr ⟨_, rfl, fun u mu => by simpa using all_eq_true.1 this u mu⟩
end Demo
end LedgerRules.Safe
#print axioms LedgerRules.Safe.Demo.good_T
