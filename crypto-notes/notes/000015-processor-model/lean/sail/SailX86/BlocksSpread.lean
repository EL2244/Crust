import SailX86.BlocksBase
/-! # Broadcasts by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem sound_wider {r : ERow} (h : ERow.Sound { r with also := fun _ _ => true }) : r.Sound := fun bs e H ok hl =>
  h bs e H (by simp only [ERow.is, Bool.and_eq_true] at ok ⊢; exact ⟨ok.1, trivial⟩) hl
theorem evexSpread_ok : ∀ r ∈ evexSpread, r.Sound := by
  rows [evexSpread]
  · e_open
    all_goals
      e_run [mv_max, Vec.broadcast, Vec.scalar] []
      post_plain; masked_write
      rw [slice_bcast _ (by omega) hj]
      val_simp [ours]
  · e_open
    all_goals (e_run [Vec.broadcastBlock] []; post_plain; unmasked 32; each_j)
  all_goals
    refine sound_wider ?_
    e_open
    all_goals
      e_run [mv_max, show max 8 32 = 32 from rfl, Vec.broadcast, Vec.scalar, Rm.op0, E.trunc] [modrm_rm_reg]
      post_plain
      first | masked_write | (rw [← BitVec.setWidth_eq (kmask _ aaa)]; masked_write)
      rw [slice_bcast _ (by omega) hj]
      val_simp [ours, hr.g _ (reg4_lt ..)]

end SailX86
