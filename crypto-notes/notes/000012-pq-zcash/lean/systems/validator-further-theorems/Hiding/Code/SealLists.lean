import Hiding.Code.LaxValidator
import Acceptance.WalletRows.PaymentStatement
import NextBlock.Code.HeldItems
/-! Seals put in; lists; the item of one group. -/
namespace ByteValidator
def reseal (b : Str) (sl : List Str) : Str := let cs := ((cols b).getD []).set 10 (body sl)
  b.take 164 ++ (hc 12 (cs.zipIdx.flatMap fun z => hc z.2 z.1) ++ body cs)
def wrapZ (bs sl : List Str) : List Str := bs.dropLast ++ bs.getLast?.toList.map (reseal · sl)
def ixOf (cs : List Str) : List (List Nat) := (((rlog cs).map (·.1)).getD []).map (·.1)
/-- The lists of the last block, as numbers of groups. -/
def listsZ (bs : List Str) : List (List Nat) := ixOf ((bs.getLast?.bind cols).getD [])
variable (c : Cfg)
/-- The item of one group. -/
def itemOf (fl : Files Lib) (g : Log) (x : Stmt) : Option Item := (rnds g (x.ty ++ (x.nx ++ x.nr)) x.stub (x.g / 8) [] 7).bind fun u =>
  ((fl.at x.step).tb.coins 0 (u.1.map (·.ans))).bind (mkItem c fl g x.step · x)
end ByteValidator
