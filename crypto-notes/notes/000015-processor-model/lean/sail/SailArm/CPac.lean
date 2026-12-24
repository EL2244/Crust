import SailArm.CSys
/-! # paciasp: the clause of the hints passes it on by an exception -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem dPaciasp (w : BitVec 32) (h : w &&& 0xffffffff#32 = 0xd503233f#32) : Decodes w (decode_pacia_aarch64_instrs_integer_pac_pacia_hint 1#3 3#4) := by
  obtain rfl : w = 0xd503233f#32 := by rw [← h]; exact (BitVec.and_allOnes (x := w)).symm
  refine ⟨712, fun σ c s Q q => ?_⟩
  sail_run [s] until [decode_pacia_aarch64_instrs_integer_pac_pacia_hint]
  rw [set_set]
  exact q.mono fun _ _ x => by sail_run; exact x
def formsCPac : List Form := [.of _ _ (fun _ => Form.paciasp) (B := Body) dPaciasp fun _ _ => paciasp]

end SailArm
