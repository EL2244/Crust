import SailX86.ShufflesMac
/-! # Unpacking, vshufps and vperm2i128 by VEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

theorem two_slice (imm : BitVec 8) (i : Nat) : (imm.extractLsb' i 2).toNat = imm.toNat >>> i % 4 := rfl
theorem slice_perm2x128 {j : Nat} (a b : BitVec 256) (imm : BitVec 8) (h : j < 4) :
    (vperm2_select a b (imm.extractLsb' 4 2) (imm.extractLsb' 7 1) ++ vperm2_select a b (imm.extractLsb' 0 2) (imm.extractLsb' 3 1)).extractLsb' (j * 64) 64 =
      if (imm.toNat >>> (4 * (j / 2))).testBit 3 then 0#64 else (if (imm.toNat >>> (4 * (j / 2))).testBit 1 then b else a).extractLsb' ((imm.toNat >>> (4 * (j / 2)) % 2 * 2 + j % 2) * 64) 64 := by
  by_cases c : j < 2
  · rw [slice_app_lo _ _ (by omega), show j / 2 = 0 by omega, show j % 2 = j by omega]; exact slice_select a b (imm.toNat >>> (4 * 0)) _ _ (two_slice ..) (by rw [bit_nat, ← Nat.shiftRight_add]) c
  · rw [slice_app_hi _ _ (by omega), show j / 2 = 1 by omega, show j * 64 - 128 = j % 2 * 64 by omega]
    exact slice_select a b (imm.toNat >>> (4 * 1)) _ _ (two_slice ..) (by rw [bit_nat, ← Nat.shiftRight_add]) (by omega)
theorem vUnpcklbw (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x60#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpunpcklbw (vexOps bs h)) := by
  shuf_vex ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, imm8_nat, Vec.unpack] at h1
    shuf_vex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0
theorem vUnpckldq (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x62#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpunpckldq (vexOps bs h)) := by
  shuf_vex ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, imm8_nat, Vec.unpack] at h1
    shuf_vex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0
theorem vUnpckhbw (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x68#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpunpckhbw (vexOps bs h)) := by
  shuf_vex ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, imm8_nat, Vec.unpack] at h1
    shuf_vex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0
theorem vUnpckhwd (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x69#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpunpckhwd (vexOps bs h)) := by
  shuf_vex ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, imm8_nat, Vec.unpack] at h1
    shuf_vex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0
theorem vUnpckhdq (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 1#2 && h.op == 0x6a#8 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vpunpckhdq (vexOps bs h)) := by
  shuf_vex ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, imm8_nat, Vec.unpack] at h1
    shuf_vex_run
    rw [slice_unpack' _ _ (by simp [isVl]) (by simp [isShort]) (by decide) hj]; two_sources j % 2 = 0
theorem vShufps (bs h) (H : vhd bs = some h) (ok : (h.map == 1 && h.pp == 0#2 && h.op == 0xc6#8 && bs.length == (h.rm bs).fin + 1 && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vshufps [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)]) := by
  shuf_vex ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, imm8_nat, lane_el] at h1
    shuf_vex_run
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | skip
    all_goals
      simp (disch := omega) only [slice_app_lo, slice_app_hi, slice_whole, two_slice, seval, if_true, if_false]
      elems [hr]
      all_goals (congr 1; omega)
theorem vPerm2i128 (bs h) (H : vhd bs = some h) (ok : (h.map == 3 && h.pp == 1#2 && h.op == 0x46#8 && !h.w && h.l && bs.length == (h.rm bs).fin + 1 && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [] (vI .vperm2i128 [.v (reg4 h.r (regF bs h.k)) h.vl, .v h.v h.vl, (h.rm bs).vop h.vl, .imm ((bs.getD (h.rm bs).fin 0#8).setWidth 64)]) := by
  shuf_vex ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩
  rm_cases
  all_goals
    vec_sem [show v < 32 by omega, nb, imm8_nat, Vec.perm2x128, lane_el] at h1
    shuf_vex_run
    rw [slice_perm2x128 _ _ _ hj]
    split
    · simp only [Vec.zero, ours]; rfl
    · split <;> elems [hr]

end SailX86
