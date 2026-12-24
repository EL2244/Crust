import FeeChannel.NodeTale
/-! Data for the kernel check of the byte node's run: the scene and two tables come from untrusted meta code; the kernel checks each hash entry, then the scene. The unsafe definition gen only collects the table of hash calls at elaboration time; no theorem mentions it. -/
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam Lean Elab Term
set_option maxRecDepth 100000
deriving instance ToExpr for Sum
deriving instance ToExpr for ChainCircuits.Row
deriving instance ToExpr for ChainCircuits.Link
deriving instance ToExpr for ChainCircuits.Pos
deriving instance ToExpr for ChainCircuits.VPub
deriving instance ToExpr for ChainCircuits.VWit
deriving instance ToExpr for ChainCircuits.SPub
deriving instance ToExpr for ChainCircuits.SWit
deriving instance ToExpr for ChainCircuits.LWit
deriving instance ToExpr for ChainCircuits.Fact
deriving instance ToExpr for ChainCircuits.Wit
deriving instance ToExpr for ChainCircuits.Note
deriving instance ToExpr for ChainCircuits.Act
deriving instance ToExpr for ChainCircuits.Cell
deriving instance ToExpr for ChainCircuits.Hd
deriving instance ToExpr for ChainCircuits.Body
deriving instance ToExpr for ChainCircuits.Cond
deriving instance ToExpr for ChainCircuits.SReq
deriving instance ToExpr for ChainCircuits.Card
deriving instance ToExpr for Safe.Pr
deriving instance ToExpr for ChainCircuits.AdF
deriving instance ToExpr for ChainCircuits.Ev
deriving instance ToExpr for ChainCircuits.PyF
deriving instance ToExpr for Node.Sc
def sc : Sc := eval% (tale oQ FF).getD {}
/-- famQ, written for any function equal to the hash -/
def FK (H) (e : H = oQ.H) : Fam (oH H) P0 H0 where
  p := (FF).p
  h := (FF).h
  Au := (FF).Au
  N t :=
    let N := hQuad_sound (two := false) (oH H) (okF.each t).1 nofun 1 2 4 (opsQuad_ord 1 .z .z QuadByteHash.p12) (opsQuad_num 1 .z .z QuadByteHash.p12)
      (by subst e; exact opsQuad_split _ _ _ _ (okF.each t).1)
    (vF t).slot ⟨N.cut, N.nfC, N.chkC, N.fileC, N.exp, N.nf_tag, N.nf_inj, by subst e; exact ((FF).N t).once⟩
  nf _ := rfl
  ok := (FF).ok
def callTab : BT W4 := eval% tabOf oQ.H (D1 oQ FF sc ++ EQ oQ FF sc.acc)
/-- the last press is thin, pays 10 under B's fingerprint, and is mined at height 4 with a 64 B memo -/
def last (o : Ops W4) (F : Fam o P0 H0) : Bool := sc.lg.any (·.1) && sc.lg.any fun l => !l.1 && (pr o F false l.2.1 l.2.2.1).any fun r => (rows sc.bl).any fun b =>
  l.2.1.q.hd.m o P0 == b.2.m o P0 && b.1 == 4 && b.2.memo.length == 2 && (r.1.1.1.outs.zip r.1.1.2.1).any fun x =>
    x.1.v == 10 && !x.2.first && x.2.fp != zero o && x.2.fp == (X o).fp o (full o P0 (X o) (aB o)).pk (dg o (full o P0 (X o) (aB o)))
unsafe def gen : IO (BT W4) := do
  let ref ← IO.mkRef BT.nil
  let H t xs := unsafeBaseIO do let y := oQ.H t xs; ref.modify (·.put (Demo.fp t xs) (t, y :: xs)); pure y
  let F := FK H lcProof
  if okN _ F sc (fun _ => callTab) && last _ F then ref.get else pure .nil
elab "tabK%" : term => do pure (toExpr (← unsafe gen))
end LedgerRules.Safe.Node
