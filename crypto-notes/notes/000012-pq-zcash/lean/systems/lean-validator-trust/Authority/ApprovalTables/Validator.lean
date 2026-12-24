import Validator.ValidatorParts.Setup
import Authority.ApprovalTables.Device
/-! The device; the validator with device and payer. -/
namespace ByteValidator
def ApTab.dev (T : ApTab) : Device := ⟨fun z k sy => let D := ApprovalWords.core T (T.wires z k).toList sy; (D.col, D.m2, D.m3), apPlaces,
  fun pc c1 c2 c3 s => ApprovalWords.expand T pc c1 c2 (apPlaces c3) s⟩
/-- Mute, if the table fails its test. -/
def devOf (hm : Str) : Device := let T := ApTab.can hm
  if T.test hm then T.dev else ⟨fun _ _ _ => (fun _ => [], fun _ => [], fun _ _ => []), fun _ => [], fun _ _ _ _ _ => ([], [], [])⟩
structure Payer where
  (X : Type) (ready : Cfg → Raws → Coin → Option (Nat × Nat)) (pay : Cfg → Raws → Wallet → Q (X × Req 1))
  (calls : X × List Str → List St) (wrap : X × List Str → Str → List Str)
def mkZ (Y : Payer) : Warden := ⟨theU, fun f : Raws => f.b0.k.hm, devOf, Y.X, Y.ready, Y.pay, Y.calls, Y.wrap⟩
end ByteValidator
