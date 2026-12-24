import Validator.WordsAndItems
import RecursiveGate.HashCasesClosed
/-! The ledger's state, and all that the node hashes beside the seals' checks. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits CompiledCircuits.Cfg List
def c0 : Cfg := ⟨1, 12⟩
variable (c : Cfg)
abbrev opsR : LedgerRules.Ops W4 := opsQuadK (dial c).nt (dial c).chid (dial c).chid QuadByteHash.p12
abbrev hsR : Hist := H0 fun _ => dial c
/-- blocks, newest first; a stamp is height, pack, proof -/
abbrev Blks := List (LedgerRules.ChainCircuits.Blk W4 × List (Mt W4))
abbrev Stamp := Nat × Pack W4 × Str
structure Led where
  st : St W4 ((hsR c).S W4) × (lane0 (W := W4) (dial c).P).S
  ch : Blks
  Q : List Stamp
/-- a listed message as calls (tags 64-66: a lane) -/
def spell (l : List (LedgerRules.Safe.Call W4)) : Used := let k := fun a : LedgerRules.Safe.Call W4 => 64 ≤ a.1 ∧ a.1 ≤ 66
  ((l.filter (!k ·)).flatMap fun a => (Msg.run c (a.1, a.2.map ofW)).1, (l.filter (k ·)).map fun a => lanesQuad (dial c).chid a.1 a.2)
/-- A level of the trees on ALL prefixes of a list: the nodes of the whole list; value and place of each prefix's last node. -/
abbrev Lev := List W4 × List (W4 × Nat)
variable (t : Nat)
def Lev.ends (s : Lev) : List ((W4 × W4) × Nat) := let a := s.1.toArray; s.2.map fun y => (if y.2 % 2 = 1 then (a.getD (y.2 - 1) .z, y.1) else (y.1, .z), y.2 / 2)
def Lev.prs (s : Lev) : List (W4 × W4) := LedgerRules.AppendTrees.pairs .z s.1 ++ s.ends.map (·.1)
def Lev.up (s : Lev) : Lev := let f := LedgerRules.ChainCircuits.nd (opsR c) t; (LedgerRules.AppendTrees.up f .z s.1, s.ends.map fun y => (f y.1.1 y.1.2, y.2))
/-- the calls below level d, and level d -/
def levs : Nat → Lev → List (LedgerRules.Safe.Call W4) × Lev
  | 0, s => ([], s)
  | d + 1, s => let y := levs d (s.up c t); (LedgerRules.ChainCircuits.tag t s.prs ++ y.1, y.2)
variable (as : List (Anc W4))
/-- the trees on the anchors of index x, and their tops -/
def ancX (x : Nat) : List (LedgerRules.Safe.Call W4) := let o := opsR c; let P := (dial c).P; let d := c.lgE + 1; let l := (as.filter (P.x ·.n = x)).map (·.word o P); let y := levs c DomainTagNumber.sp d (l, l.zipIdx)
  let r := LedgerRules.ChainCircuits.root o DomainTagNumber.sp d ((as.filter (P.x ·.n + 1 = x)).map (·.word o P)); y.1 ++ (.z :: y.2.1.take 1 ++ y.2.2.map (·.1)).map fun p => (DomainTagNumber.sp, [r, p])
def ancs : List (LedgerRules.Safe.Call W4) := let P := (dial c).P; as.map (fun a => LedgerRules.ChainCircuits.ancC (opsR c) (.ofNat (P.x a.n)) a.rt a.hr a.sp) ++ (as.map (P.x ·.n)).eraseDups.flatMap (ancX c as)
/-- the messages of the chain -/
def msgs (s : Led c) : List (LedgerRules.Safe.Call W4) := let o := opsR c; let P := (dial c).P; let m := s.ch.map (mb o); let vs := viewsM o P m; let lv := leavesM m; let n := P.x vs.length + 1
  let r := lv.map (LedgerRules.ChainCircuits.root o DomainTagNumber.nd P.dI); let f := (Array.range (n + 1)).map (setOf P false vs); let f := fun w => f[w]?.getD (setOf P false vs w)
  ((1043, [zero o]) :: (range 8).map fun j => ca (emp o j) (emp o j)) ++ (ancs c (archS o P (hsR c) (schC fun _ => dial c) m).ancs ++ (lv.flatMap (LedgerRules.Safe.treeC o (zero o) DomainTagNumber.nd P.dI) ++
    (levs c DomainTagNumber.nd P.dH (r, r.zipIdx)).1) ++ (bodies (s.ch.map (·.1))).flatMap (LedgerRules.Safe.hdC o ·.toHd) ++ (mints s.ch).flatMap fun m => [cmC o m.2.1 (mintPsi o m.1) m.2.2, (DomainTagNumber.mt, [o.num m.1])]) ++
    (filesCQuad o false f (n - 1) ++ CompiledCircuits.Cfg.rowsN o 13 8 f n) ++ s.Q.flatMap fun q => (evH o P q.2.1 [] []).own o P 4094 q.2.1
/-- the model's chain in the words of the ledger rules -/
def toBody (t : Nat) (b : LedgerRules.ChainCircuits.Body W4) : Body := ⟨⟨b.n.toNat, b.vbal.toNat, b.branch.toNat, b.till.toNat, ofW (.ofNat b.coin), ofW b.lane, b.As.map ofW, b.memo.map ofW⟩, t, b.x.toNat, b.pairs.map (.map ofW ofW), b.fee.toNat, ofW b.cmF⟩
def toChain : Blks → Chain
  | [] => ⟨0, [], []⟩
  | l :: r => let x := toChain r; ⟨r.length + 1, x.bodies ++ l.1.flatten.map (toBody r.length ·.1), x.mints ++ l.2.map fun m => (r.length, ofW (.ofNat m.1), ofW m.2.1, m.2.2.toNat)⟩
deriving instance DecidableEq for Body, Chain
end ReadStatement
