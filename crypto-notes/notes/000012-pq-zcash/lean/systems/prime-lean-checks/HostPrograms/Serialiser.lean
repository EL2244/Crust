import LedgerSpec.Consensus
/-! The wire, writer's side. -/
namespace PrimeDesign.Wire
variable {α : Type}
def le : Nat → Nat → Str | 0, _ => [] | k + 1, n => .ofNat (n % 256) :: le k (n / 256)
def be (w : W) : Str := (le 32 w.toNat).reverse
def compact (n : Nat) : Str := if n < 253 then le 1 n else if n < 65536 then le 1 253 ++ le 2 n else le 1 254 ++ le 4 n
def blobE (s : Str) : Str := compact s.length ++ s
def listE (f : α → Str) (l : List α) : Str := compact l.length ++ l.flatMap f
def inE (i : TIn × Str) : Str := be i.1.id ++ (le 8 i.1.amt ++ (le 1 i.1.alg ++ (blobE i.1.key ++ blobE i.2)))
def outE (o : W × Nat) : Str := be o.1 ++ le 8 o.2
def pairE (p : W × W) : Str := be p.1 ++ be p.2
def trE : Option StampPart → Str | none => [] | some s => be s.anchor ++ (be s.cT ++ (listE be s.guests ++ blobE s.proof))
def encTx (t : Tx) : Str := let b := t.body; let x := b.eff
  listE inE (x.ins.zip t.sigs) ++ (listE outE x.outs ++ (blobE x.rest ++ (le 4 x.exp ++ if x.on then le 1 (if t.stamp.isSome then 1 else 2) ++ (le 8 (x.vb % 2 ^ 64).toNat ++
  (listE be x.rks ++ (be x.fcw ++ (blobE x.memo ++ (b.pairs.flatMap pairE ++ (le 8 b.fee ++ (be b.chg ++ trE t.stamp))))))) else le 1 0)))
def enc (l : List Tx) : Str := listE encTx l
end Wire
/-- A block of one transaction. -/
def ser (t : Tx) : Str := Wire.enc [t]
end PrimeDesign
