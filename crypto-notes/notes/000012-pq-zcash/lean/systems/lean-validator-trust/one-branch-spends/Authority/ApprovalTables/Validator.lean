import Validator.ValidatorParts.Validator
import Authority.ApprovalTables.Sig
import Authority.ApprovalTables.RoundPoints
import Authority.ApprovalTables.Tx
import Authority.ApprovalTables.ApprovalReference
import Authority.ApprovalTables.AesTable
import Authority.ApprovalTables.Census
import Authority.ApprovalTables.Device
/-! theV with more tests, and its approvals. -/
namespace ByteValidator
variable {X : Type} (M : Mods X)
def txTest (c : Cfg) (fl : Files X) (g : Log) (bs : List Str) : Bool :=
  (ledgerV c fl.net g bs).any fun z => txOk c bs (z.2.flatMap (·.ys)) && (seats z.2).length ≤ 2 ^ 44
def mkW (hm : Files X → Str) (dev : Files X → Device) : Warden :=
  {mkV M with
    run := fun c fl r g bs => ((mkV M).run c fl r g bs).filter fun _ => txTest c fl g bs
    hm := hm
    dev := dev
    apps := fun c fl g bs => (appsOf c fl g bs).map (·.pub)}
def Files.fixedCan (fl : Files Lib) : Bool := (fl.aty.length == 32 && fl.x.ap.hm.length == 144) && fl.tb.censusFacts fl.x.ap.hm && fl.x.ap.test fl.x.ap.hm
def theN : Mods Lib := {theM with ok := fun c fl r => theM.ok c fl r && fl.fixedCan && fl.x.pair.P.selfTestA fl.x.pair.fw fl.fa fl.tb r}
def ApTab.dev (T : ApTab) : Device := ⟨fun z k sy => let D := ApprovalWords.core T (T.wires z k).toList sy; (D.col, D.m2, D.m3), apPlaces,
  fun pc c1 c2 c3 s => ApprovalWords.expand T pc c1 c2 (apPlaces c3) s⟩
def theW : Warden := mkW theN (·.x.ap.hm) (·.x.ap.dev)
end ByteValidator
