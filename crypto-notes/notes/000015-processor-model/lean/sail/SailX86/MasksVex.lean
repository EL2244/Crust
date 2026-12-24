import SailX86.MasksVal
/-! # Comparisons and absolute values by VEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem s8 : short 8 := .inl rfl
theorem s16 : short 16 := .inr (.inl rfl)
theorem s32 : short 32 := .inr (.inr rfl)
theorem vCmpgtb (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x64#8 bs h = true) : Executes bs [] (vI .vpcmpgtb (vexOps bs h)) := by
  vex_bin (binop_spec _ 8 _ (m_e2 s8))
  all_goals val_elems (m_cmpgt s8) (m_cmpgt_same s8)
theorem vCmpgtd (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x66#8 bs h = true) : Executes bs [] (vI .vpcmpgtd (vexOps bs h)) := by
  vex_bin (binop_spec _ 32 _ (m_e2 s32))
  all_goals val_elems (m_cmpgt s32) (m_cmpgt_same s32)
theorem vCmpeqb (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x74#8 bs h = true) : Executes bs [] (vI .vpcmpeqb (vexOps bs h)) := by
  vex_bin (binop_spec _ 8 _ (m_e1 s8))
  all_goals val_elems (m_cmpeq s8) (m_cmpeq_same s8)
theorem vCmpeqw (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x75#8 bs h = true) : Executes bs [] (vI .vpcmpeqw (vexOps bs h)) := by
  vex_bin (binop_spec _ 16 _ (m_e1 s16))
  all_goals val_elems (m_cmpeq s16) (m_cmpeq_same s16)
theorem vCmpeqd (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x76#8 bs h = true) : Executes bs [] (vI .vpcmpeqd (vexOps bs h)) := by
  vex_bin (binop_spec _ 32 _ (m_e1 s32))
  all_goals val_elems (m_cmpeq s32) (m_cmpeq_same s32)
def vexOkUn (op : Byte) (bs : List Byte) (h : VH) : Bool :=
  h.map == 2 && h.pp == 1#2 && h.op == op && h.v == 0 && bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)
set_option hygiene false in
macro "vex_abs " k:term:max a:term:max : tactic => `(tactic| (
  unfold vexOkUn at ok
  vex_open
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [nb, reg4_lt] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [] using [abs_spec $k]
    post_plain
    plain_write
    rw [slice_lanes hj]
    simp only [Vec.zero]
    elems [hr]
    simpa (disch := omega) only [slice_wide, Nat.reduceSub, BitVec.ofNat_eq_ofNat] using m_abs $a _))
theorem vAbsw (bs h) (H : vhd bs = some h) (ok : vexOkUn 0x1d#8 bs h = true) : Executes bs [] (vI .vpabsw [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl]) := by
  vex_abs 16 (.inl rfl)
theorem vAbsd (bs h) (H : vhd bs = some h) (ok : vexOkUn 0x1e#8 bs h = true) : Executes bs [] (vI .vpabsd [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl]) := by
  vex_abs 32 (.inr rfl)

end SailX86
