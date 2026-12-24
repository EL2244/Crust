import SailArm.DecACond
import SailArm.DecALogic
import SailArm.DecASum
import SailArm.DecCBit
import SailArm.DecCBr
import SailArm.DecCDit
import SailArm.DecCMul
import SailArm.DecCSys
import SailArm.DecExtra
import SailArm.DecGoM3
import SailArm.DecGoVMul
import SailArm.DecGoVShift
import SailArm.DecInt1
import SailArm.DecLanesMul
import SailArm.DecLanesPerm
import SailArm.DecLanesScalar
import SailArm.DecLanesTbl
import SailArm.DecMemG2
import SailArm.DecMemR
import SailArm.DecMemRV
import SailArm.DecMemS2
import SailArm.DecMemV2
import SailArm.DecPair
import SailArm.DecSveMul
import SailArm.DecSveSat
import SailArm.DecVShift
import SailArm.DecVdArith
import SailArm.DecVdLogic
import SailArm.DecVdMove
import SailArm.DecVdShl
import SailArm.DecAAdr
import SailArm.DecNWide
import SailArm.DecNCmp
import SailArm.DecNIns
import SailArm.DecNSat
import SailArm.DecNDot
import SailArm.DecNAes
import SailArm.DecNSha
import SailArm.DecNDiv
import SailArm.DecNInt
import SailArm.DecNFpsr
import SailArm.DecNMem
import SailArm.DecSveAdd
import SailArm.DecSveMove
import SailArm.DecSveVl
import SailArm.CPac
import SailArm.Inhabit
import Isa.A64.Decode
/-! # All forms -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

def forms : List Form := formsACond ++ formsALogic ++ formsASum ++ formsCBit ++ formsCBr ++ formsCDit ++ formsCMul ++ formsCSys ++ formsExtra ++ formsGoM3 ++ formsGoVMul ++ formsGoVShift ++ formsInt1 ++ formsLanesMul ++ formsLanesPerm ++ formsLanesScalar ++ formsLanesTbl ++ formsMemG2 ++ formsMemR ++ formsMemRV ++ formsMemS2 ++ formsMemV2 ++ formsPair ++ formsSveMul ++ formsSveSat ++ formsVShift ++ formsVdArith ++ formsVdLogic ++ formsVdMove ++ formsVdShl ++ formsAAdr ++ formsNWide ++ formsNCmp ++ formsNIns ++ formsNSat ++ formsNDot ++ formsNAes ++ formsNSha ++ formsNDiv ++ formsNInt ++ formsNFpsr ++ formsNMem ++ formsSveAdd ++ formsSveMove ++ formsSveVl ++ formsCPac

/-- Every form refines. -/
theorem forms_refine : ∀ F ∈ forms, ∀ w i, F.fits w i = true → Refines w i (F.off w) := fun _ _ _ _ => Form.refines
theorem nop_refines : Refines nopW .nop none := Form.refines (F := fCSys0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem rows_eq : rows = forms.map (·.row) := by kernel_rfl
/-- What the decoder reads refines. -/
theorem decode_refines (h : decode w = some x) : RefinesWord w x := by
  simp only [decode, Option.map_eq_some_iff] at h
  obtain ⟨r, h, rfl⟩ := h
  have k := List.find?_some h
  obtain ⟨F, -, rfl⟩ := List.mem_map.1 (rows_eq ▸ List.mem_of_find?_eq_some h)
  intro T σ s s' e μ o sym u R C N a b
  refine Form.refines (F := F) (by simpa [Form.fits] using k) T σ s s' e μ _ sym u R C N rfl (fun d hd => ?_) a b
  have v (reg ld) : E.eval sym (s.rip + 4) reg ld (.add .next (.c (d - 4))) = s.rip + d := by rw [eval_add, eval_next, eval_c, BitVec.add_assoc, BitVec.add_comm 4, BitVec.sub_add_cancel]
  refine ⟨operand (F.row.read w).ins d, _, by simp only [Form.off] at hd; simp [Instr.seenBy, hd], ?_, v⟩
  unfold operand; split <;> rfl

end SailArm
