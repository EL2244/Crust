import LedgerSpec.Consensus
import ExecutableRuns.ProverHelpers
/-! The wire, writer's side. -/
namespace RunHarness
open PrimeDesign
def be (w : W) : Str := (bytesOf w).reverse
def blobE (s : Str) : Str := compact s.length ++ s
def encTx (t : Tx) : Str := let b := t.body; let x := b.eff
  compact x.ins.length ++ (x.ins.zip t.sigs).flatMap (fun (i, g) => be i.id ++ le 8 i.amt ++ le 1 i.alg ++ blobE i.key ++ blobE g) ++
  compact x.outs.length ++ x.outs.flatMap (fun o => be o.1 ++ le 8 o.2) ++ blobE x.rest ++ le 4 x.exp ++
  if !x.on then [0] else
  [if t.stamp.isSome then 1 else 2] ++ le 8 (x.vb % 2 ^ 64).toNat ++ compact x.rks.length ++ x.rks.flatMap be ++ be x.fcw ++ blobE x.memo ++
  b.pairs.flatMap (fun p => be p.1 ++ be p.2) ++ le 8 b.fee ++ be b.chg ++
  match t.stamp with
  | none => []
  | some s => be s.anchor ++ be s.cT ++ compact s.guests.length ++ s.guests.flatMap be ++ blobE s.proof
def encBlock (l : List Tx) : Str := compact l.length ++ l.flatMap encTx
/-- TOY proof check: the proof is the statement itself. Extracted is then tested apart, against eval. -/
def accToy (a A : W) (p : Str) : Bool := p == be a ++ be A
end RunHarness
