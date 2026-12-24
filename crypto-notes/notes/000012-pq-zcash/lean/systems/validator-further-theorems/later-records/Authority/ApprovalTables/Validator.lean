import Validator.ValidatorParts.Setup
import Authority.ApprovalTables.Device
/-! The device; the validator with device. -/
namespace ByteValidator
def ApTab.dev (T : ApTab) : Device := ⟨fun z k sy => let D := ApprovalWords.core T (T.wires z k).toList sy; (D.col, D.m2, D.m3), apPlaces,
  fun pc c1 c2 c3 s => ApprovalWords.expand T pc c1 c2 (apPlaces c3) s⟩
/-- Mute, if the table fails its test. -/
def devOf (hm : Str) : Device := let T := ApTab.can hm
  if T.test hm then T.dev else ⟨fun _ _ _ => (fun _ => [], fun _ => [], fun _ _ => []), fun _ => [], fun _ _ _ _ _ => ([], [], [])⟩
def mkZ : Warden := ⟨theU, fun f : Raws => f.b0.k.hm, devOf⟩
end ByteValidator
