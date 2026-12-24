import FeeChannel.HeadSync
/-! MODEL: the test tagd, and a reader that follows every fact on the lists alone; no nf table, file or audit cursor. Slots 143-147. -/
namespace LedgerRules.ChainCircuits.FeePay
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (G : Nat) (dg : Lst → W)
/-- on the link of (pk, dg): a thin line's evidence, or a close's -/
def atZero (q : SReq W) (y : W × W × Ev W) : Bool := cks P [(144, y.2.2.os.contains (owOf (val o) au y.2.2.bl)), (145, 3 ≤ q.hd.n)] && q.first.toList.any fun n =>
  cks P [(146, n == bat o (X.lnk o au vr y.1 y.2.1) y.2.2.cm y.2.2.x n.psi n.v), (147, n.psi == cellOf (val o) (rkOf (val o) P y.2.2.al y.2.2.os) y.2.2.rest)]
/-- tagged, or a baton at place 0 -/
def tagd (zs : List (W × W × Ev W)) (q : SReq W) : Bool := P.off (.slot 143) || X.marked o (X.ck o vr) q.hd || zs.any (X.atZero o P au vr q)
def sysO : LightReaderBox.Sys (Ft W) (Vw W) (Ft W) := let Y := X.sysH o P Hs au vr
  { Y with lim := fun x f => Y.lim x f && (x.rx || x.bat o vr), files := fun x r => x.t < r.t && X.lead0 o P Hs x r.toHed }
def askO (s : SrvH W) (ls : List (Nat × Lst)) (f : Nat) (x : Ft W) : Option (Option (Vw W)) := let w := X.wordF o P Hs x f
  (((ls.filter (·.1 * G / P.E == f)).mapM (X.tryH o P G s (X.cut 8 w))).map fun l =>
    (lowest (l.flatten.filter fun b => b.t / P.E == f && (X.sysO o P Hs au vr).files x (view o P s w b))).map (view o P s w)).filter (·.all fun r => (X.nextM o P Hs au vr r x).isSome)
/-- one Sync; ow: the session has owed rows, so it keeps what it proved and stores no digest -/
def syncT (ow : Bool) (s : SrvH W) (a : WalH W) : Option (WalH W) :=
  let w := (a.seen.zipIdx.takeWhile fun y => dg y.1 == s.dig y.2).length; let ws := List.range' w (s.tip / G + 1 - w)
  (if ow then some (ws.filterMap (X.winM o P au vr G s)) else ws.mapM (X.winM o P au vr G s)).bind fun rs => let ask := X.askO o P Hs au vr G s (rs.map (·.1))
  ((X.sysO o P Hs au vr).sync (fun f x => if ow then some (ask f x).join else ask f x) (fun _ => s.tip / P.E + 1) (fun _ => w * G) 0 s.tip a.toAdv (rs.flatMap (·.2))
    (P.off (.slot 134))).map (⟨·, if ow then a.seen else a.seen.take w ++ rs.map (·.1.2)⟩)
/-- the same with no step counter: the session ends in a' -/
def SyncT (ow : Bool) (s : SrvH W) (a a' : WalH W) : Prop :=
  let w := (a.seen.zipIdx.takeWhile fun y => dg y.1 == s.dig y.2).length; let ws := List.range' w (s.tip / G + 1 - w)
  ∃ rs, (if ow then some (ws.filterMap (X.winM o P au vr G s)) else ws.mapM (X.winM o P au vr G s)) = some rs ∧ let ask := X.askO o P Hs au vr G s (rs.map (·.1))
  ∃ v, (X.sysO o P Hs au vr).Sync (fun f x => if ow then some (ask f x).join else ask f x) (fun _ => s.tip / P.E + 1) (fun _ => w * G) 0 a.toAdv (rs.flatMap (·.2))
    (P.off (.slot 134)) v ∧ ⟨v, if ow then a.seen else a.seen.take w ++ rs.map (·.1.2)⟩ = a'
/-- the words that an own head files, from its n pairs -/
def words (s : SrvH W) (h : Hed W) : Option (List W) := ((List.range h.n.toNat).mapM (view o P s h.A h).cel).map (·.filterMap (·.map fun g => if h.x.toNat = h.t / P.E then g.1 else g.2))
/-- held notes (and mints) that no own head spends -/
def balT (s : SrvH W) (a : WalH W) : Option (List (Note W)) := ((heads a).mapM fun h => (words o P s h).map (h.t / P.E, ·)).map fun l =>
  ((a.S ++ (X.mintI o P au vr s.mints).map (·.ft o)).filterMap fun | .hld t y => if l.any fun u => u.2.contains (X.wordF o P Hs (.hld t y) u.1) then none else some y.2 | _ => none).eraseDups
end LedgerRules.ChainCircuits.FeePay
