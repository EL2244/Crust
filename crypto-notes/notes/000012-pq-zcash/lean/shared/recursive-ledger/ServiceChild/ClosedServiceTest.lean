import LedgerRules.PayHiddenChildCheck
import ServiceChild.SideTests
import ServiceChild.CompiledPolyTest
/-! The closed test of hv with the service child on the bytes (as Cfg.checkQ). -/
namespace CompiledCircuits.Cfg
def serv (c : Cfg) : ServiceTables.Sh := ServiceTables.pinned ((LedgerRules.ChainCircuits.encW c.chid).l.map (·.toNat))
def cvx (c : Cfg) (t : Nat) : Leaf.Dg := if t = 1044 then Leaf.Z else c.cv t
def checkSv (c : Cfg) (R : Rel LedgerRules.ChainCircuits.Ck) (b : ByteArray) (cap j : Nat) (p : Prog) (L : Lay) (g : Prog × Lay) (m : HiddenVerifierText.Map) (e : Prog × Lay) : Bool := let T := tableC b
  R.checkCL c.cvx [ServiceTables.stm c.serv] b cap j false p L [g] && ServiceTables.checkAsk c.serv T cap (index T).find ((p.port.map (·.2)).drop 4) m e.1 e.2 &&
    (List.range 55).all (fun j => g.2.var (193 + j) = vr (m.c (193 + j))) && ServiceTables.okAll c.serv.chid && ServicePolyTest.omOk c.serv
end CompiledCircuits.Cfg
