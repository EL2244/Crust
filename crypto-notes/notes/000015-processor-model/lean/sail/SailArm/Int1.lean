import SailArm.Alu
/-! # Sums -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

theorem xAddShift (d n m : BitVec 5) (sf setf sub : Bool) (k : Nat) (ty : ShiftType) :
    Body (execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg d.toNat (width sf) m.toNat n.toNat setf k ty sub) []
      (.addsub sub setf sf d.toNat n.toNat (.reg m.toNat (shOf ty) k)) none := by
  intro s s' e μ ops sym u _ h1 h2
  have hw := width_cases sf
  simp only [A64.sem, src] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  simp [ours, Option.bind_eq_some_iff] at h1
  obtain ⟨_, ⟨hk, rfl⟩, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  have ha := hr.rd (sym := sym) (nx := s.rip + 4) (ld := fun _ => 0) n.isLt l
  have hb := eval_shifted (ty := ty) hw hk (hr.rd (sym := sym) (nx := s.rip + 4) (ld := fun _ => 0) m.isLt l)
  cases sub <;> cases setf <;> sail_run <;> post_plain <;> ours_simp [ha, hb, tr_eq (X _ _)] <;> sum_done d.isLt

theorem addShift (Rd Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (sh : BitVec 2) (S op sf : BitVec 1) (ok : (sh != 3#2 && (sf == 1#1 || imm6.extractLsb' 5 1 == 0#1)) = true) :
    Body (decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm sh S op sf) []
      (.addsub (op == 1#1) (S == 1#1) (sf == 1#1) Rd.toNat Rn.toNat (.reg Rm.toNat (shiftOf sh) imm6.toNat)) none := by
  simp only [shiftOf_eq] at *
  refine .via (xAddShift _ _ _ _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> simp at ok <;> sail_run [ok] until [execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg] <;> exact q

end SailArm
