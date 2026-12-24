import SailX86.KBase
/-! # mov of a byte or a constant, movzx, movsx -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem movByte (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x88#8 && !(h.rm bs h.k).isReg && (h.rex || reg4 h.r (regF bs h.k) < 4) && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .mov [(h.rm bs h.k).op 8, .r (reg4 h.r (regF bs h.k)) 8]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hm'⟩, h8⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  k_open
  rm_cases <;> cases hm'
  k_sem []
  open_access
  sail_run [hc.long] using [sc] until [fetch_modrm]
  run_rm []
  post_store
  · exact bytes_one (by omega) (by val_simp [hr.g _ (reg4_lt ..)])
  · sail_inv
theorem movImm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xc7#8 && regF bs h.k == 0#3 && bs.length == (h.rm bs h.k).fin + 4) = true) :
    Executes bs [] (sI .mov [(h.rm bs h.k).op h.os, .imm (immOs h.w (imm bs (h.rm bs h.k).fin 4))]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, dg⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  k_open
  rm_cases <;> cases w
  all_goals
    k_sem [immOs]
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    run_rm [dg]
    first
    | post_plain; exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [])
    | post_store
      · exact bytes_one (by omega) (by val_simp [])
      · sail_inv
theorem movB8 (bs h) (H : hd bs = some h) (ok : (h.plain && h.op.extractLsb' 3 5 == 0x17#5 && bs.length == h.k + h.os / 8) = true) :
    Executes bs [] (sI .mov [.r (reg4 h.b (h.op.extractLsb' 0 3)) h.os, .imm (if h.w then imm bs h.k 8 else (imm bs h.k 4).setWidth 64)]) := by
  k_hd
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ho⟩, hl⟩ := ok
  have : ∀ op : Byte, op.extractLsb' 3 5 = 0x17#5 → op = 0xb8#8 ∨ op = 0xb9#8 ∨ op = 0xba#8 ∨ op = 0xbb#8 ∨ op = 0xbc#8 ∨ op = 0xbd#8 ∨ op = 0xbe#8 ∨ op = 0xbf#8 := by decide
  k_open
  rcases this op ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases w
  all_goals
    simp only [seval, if_true, if_false, Bool.false_eq_true] at hl
    k_sem []
    open_access
    sail_run [hc.long, p] using [sc]
    post_plain
    exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [])
/-- 0f b6, b7: movzx; be, bf: movsx -/
theorem movExt (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && (bs.getD h.k 0#8 &&& 0xf6#8) == 0xb6#8 &&
      (bs.getD h.k 0#8 &&& 1#8 == 1#8 || h.rex || (h.rm bs (h.k + 1)).n < 4) && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [] (sI (if bs.getD h.k 0#8 &&& 8#8 = 0#8 then .movzx else .movsx)
      [.r (reg4 h.r (regF bs (h.k + 1))) h.os, (h.rm bs (h.k + 1)).op (if bs.getD h.k 0#8 &&& 1#8 = 0#8 then 8 else 16)]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ho⟩, h8⟩, hl⟩ := ok
  have : ∀ op : Byte, op &&& 0xf6#8 = 0xb6#8 → op = 0xb6#8 ∨ op = 0xb7#8 ∨ op = 0xbe#8 ∨ op = 0xbf#8 := by decide
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rcases this _ ho with o | o | o | o <;> rm_cases <;> cases w
  all_goals
    simp only [o, seval, false_or, if_true, if_false] at h1 h8
    k_sem []
    open_access
    sail_run [hc.long, p, o] using [sc] until [fetch_modrm]
    run_rm []
    post_plain
    exact Regs.setG (by sail_inv) (reg4_lt ..) (by val_simp [hr.g _ (reg4_lt ..), BitVec.setWidth_setWidth_of_le])

end SailX86
