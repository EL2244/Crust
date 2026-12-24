import SailArm.ASum
/-! # Logical instructions, wide moves -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 400000

def aLog : LogicalOp → Logic | .LogicalOp_AND => .and | .LogicalOp_ORR => .orr | .LogicalOp_EOR => .eor
def aLogV (op : LogicalOp) (x y : BitVec w) : BitVec w := match op with | .LogicalOp_AND => x &&& y | .LogicalOp_ORR => x ||| y | .LogicalOp_EOR => x ^^^ y
def aOpc (opc : BitVec 2) : LogicalOp := if opc = 1 then .LogicalOp_ORR else if opc = 2 then .LogicalOp_EOR else .LogicalOp_AND
theorem a_and (x y : BitVec w) : x.setWidth 64 &&& y.setWidth 64 = (x &&& y).setWidth 64 := BitVec.setWidth_and.symm
theorem a_or (x y : BitVec w) : x.setWidth 64 ||| y.setWidth 64 = (x ||| y).setWidth 64 := BitVec.setWidth_or.symm
theorem a_xor (x y : BitVec w) : x.setWidth 64 ^^^ y.setWidth 64 = (x ^^^ y).setWidth 64 := BitVec.setWidth_xor.symm
theorem a_not (x : BitVec w) (h : w ≤ 64) : tr w (~~~ x.setWidth 64) = (~~~x).setWidth 64 := by rw [tr, BitVec.setWidth_not h, wide_narrow _ h]
theorem a_logFlags {x : BitVec w} (hw : w = 32 ∨ w = 64) :
    ((x.setWidth 64).extractLsb' (w - 1) 1).setWidth 64 = (x.extractLsb' (((w : Int) - 1).toNat + 0) 1).setWidth 64 ∧ Op.eval .eqz (x.setWidth 64) 0 0 = (IsZeroBit x).setWidth 64 ∧
    0#64 = (0#1).setWidth 64 ∧ 0#64 = (0#1).setWidth 64 := by
  have l : w ≤ 64 := by omega
  have := nz_flags hw (wide_narrow x l)
  rw [tr_wide _ l] at this
  simp only [this, show ((w : Int) - 1).toNat + 0 = w - 1 by omega, true_and]
  refine ⟨?_, rfl, rfl⟩
  rw [← bit_wide]; simp [IsZeroBit, isZero_eq, bit]

theorem xLogShift (d n m : BitVec 5) (sf setf inv : Bool) (op : LogicalOp) (k : Nat) (ty : ShiftType) :
    Body (execute_aarch64_instrs_integer_logical_shiftedreg d.toNat (width sf) inv m.toNat n.toNat op setf k ty) []
      (.logic (aLog op) setf inv sf d.toNat n.toNat (.reg m.toNat (shOf ty) k)) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem, src] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  by_cases hk : k < w
  case neg => simp [ours, hk, Nat.le_of_not_lt hk] at h1
  cases op <;> cases setf <;> cases inv <;> simp [aLog, ours, Nat.not_le_of_lt hk] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    have hb := eval_shifted (ty := ty) hw hk (hr.rd (sym := sym) (nx := s.rip + 4) (ld := fun _ => 0) m.isLt l)
    sail_run until [IsZeroBit]
    post_plain
    ours_simp [hr.rd n.isLt l, hb, tr_eq (X _ _), a_not, a_and, a_or, a_xor, tr_wide]
    first | exact hr.setX d.isLt rfl | exact hr.flagsX d.isLt (a_logFlags hw) rfl rfl
theorem logicOf_eq : ∀ x, logicOf x = aLog (aOpc x) := by decide
theorem logShift (Rd Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (N : BitVec 1) (sh opc : BitVec 2) (sf : BitVec 1) (ok : (sf == 1#1 || imm6.extractLsb' 5 1 == 0#1) = true) :
    Body (decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N sh opc sf) []
      (.logic (logicOf opc) (opc == 3#2) (N == 1#1) (sf == 1#1) Rd.toNat Rn.toNat (.reg Rm.toNat (shiftOf sh) imm6.toNat)) none := by
  simp only [logicOf_eq, shiftOf_eq] at *
  refine .via (xLogShift _ _ _ _ _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp at ok <;> sail_run [ok] until [execute_aarch64_instrs_integer_logical_shiftedreg] <;> exact q

theorem xLogImm (d n : BitVec 5) (sf setf : Bool) (op : LogicalOp) (imm : BitVec (width sf)) :
    Body (execute_aarch64_instrs_integer_logical_immediate d.toNat (width sf) imm n.toNat op setf) []
      (.logic (aLog op) setf false sf (aDst setf d) n.toNat (.imm (imm.setWidth 64))) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem, src] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  have li : (imm.setWidth 64).toNat < 2 ^ w := by rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) imm.isLt
  rw [if_pos li] at h1
  generalize hi : imm.setWidth 64 = i at h1
  rcases orSp_cases d with ⟨hd, ed⟩ | ⟨hd, ed⟩ <;> cases op <;> cases setf <;> simp [aLog, aDst, ed, ours, Option.bind_eq_some_iff] at h1
  all_goals
    first | (have : ∃ _, wr _ 32 _ = _ ∧ _ := h1; clear this; rcases hw with rfl | rfl <;> simp [a_wr_sp32, ours] at h1; take_sem; have hw : 64 = 32 ∨ 64 = 64 := .inr rfl) | take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run until [IsZeroBit]
    post_plain
    ours_simp [hr.rd n.isLt l, ← hi, tr_eq (X _ _), a_and, a_or, a_xor, tr_wide]
    first | exact hr.setX d.isLt rfl | exact hr.flagsX d.isLt (a_logFlags hw) rfl rfl | exact hr.setSp rfl | skip

/-- DecodeBitMasks, as a condition and a value -/
def aLen (N : BitVec 1) (imms : BitVec 6) : Int := HighestSetBit (N +++ ~~~imms)
def aLevels (N : BitVec 1) (imms : BitVec 6) : BitVec 6 := Sail.BitVec.zeroExtend (Ones (n := aLen N imms)) 6
def aMaskOk (N : BitVec 1) (imms immr : BitVec 6) (M : Nat) : Bool :=
  let len := aLen N imms
  let s := (imms &&& aLevels N imms).toNat
  let r := (immr &&& aLevels N imms).toNat
  let esize := Sail.Int.shiftl 1 len
  !decide (len < 1) && decide (M ≥ esize.toNat) && decide (6 ≥ len) && !(imms &&& aLevels N imms == aLevels N imms) && decide (esize ≥ (s : Int) + 1) &&
    decide (esize ≥ ((integer_subrange ((s : Int) - r) (len - 1) 0).toNat : Int) + 1) && (esize * Int.ediv M esize == M)
def aMask (N : BitVec 1) (imms immr : BitVec 6) (M : Nat) : BitVec M :=
  let esize := Sail.Int.shiftl 1 (aLen N imms)
  let welem : BitVec esize.toNat := Sail.BitVec.zeroExtend (Ones (n := (((imms &&& aLevels N imms).toNat : Int) + 1).toNat)) esize.toNat
  (Sail.BitVec.replicateBits (ROR welem (immr &&& aLevels N imms).toNat) (Int.ediv M esize).toNat).setWidth M
theorem a_masks {Q : BitVec M × BitVec M → St → Prop} (ok : aMaskOk N imms immr M = true) (q : ∀ t, Q (aMask N imms immr M, t) σ) : WP (DecodeBitMasks N imms immr true M) σ Q F := by
  simp only [aMaskOk, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := ok
  unfold DecodeBitMasks
  exact .bind (.ite_neg (ne_true_of_eq_false a) (.pure' (.bind (.assert b (.bind (.assert c (.bind (.ite_neg (ne_true_of_eq_false d) (.pure'
    (.bind (.assert e (.bind (.assert f (.bind (.assert g (.pure' (q _)))))))))))))))))
theorem bitmask_eq : ∀ (sf N : BitVec 1) (imms immr : BitVec 6), ((sf == 1#1 || N == 0#1) && maskOk N imms) = true →
    aMaskOk N imms immr (width (sf == 1#1)) = true ∧ bitmask N imms immr sf = (aMask N imms immr (width (sf == 1#1))).setWidth 64 := by decide +kernel
theorem logImm (Rd Rn : BitVec 5) (imms immr : BitVec 6) (N : BitVec 1) (opc : BitVec 2) (sf : BitVec 1) (ok : ((sf == 1#1 || N == 0#1) && maskOk N imms) = true) :
    Body (decode_and_log_imm_aarch64_instrs_integer_logical_immediate Rd Rn imms immr N opc sf) []
      (.logic (logicOf opc) (opc == 3#2) false (sf == 1#1) (aDst (opc == 3#2) Rd) Rn.toNat (.imm (bitmask N imms immr sf))) none := by
  rw [logicOf_eq, (bitmask_eq sf N imms immr ok).2]
  replace ok : ((sf == 1#1 || N == 0#1) && aMaskOk N imms immr (width (sf == 1#1))) = true := by rw [(bitmask_eq sf N imms immr ok).1, (Bool.and_eq_true_iff.1 ok).1]; rfl
  refine .via (xLogImm _ _ _ _ _ _) fun σ c _ Q q => ?_
  rw [Bool.and_eq_true] at ok
  obtain ⟨o1, o2⟩ := ok
  rcases bv1 sf with rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp at o1 <;> (try subst o1) <;> sail_run until [DecodeBitMasks] <;> refine a_masks o2 fun t => ?_ <;>
    sail_run until [execute_aarch64_instrs_integer_logical_immediate] <;> exact q

/-! ## Wide moves -/

def aMov : MoveWideOp → MovW | .MoveWideOp_N => .movn | .MoveWideOp_Z => .movz | .MoveWideOp_K => .movk
def aMovOp (opc : BitVec 2) : MoveWideOp := if opc = 0 then .MoveWideOp_N else if opc = 2 then .MoveWideOp_Z else .MoveWideOp_K
theorem a_movImm (imm : BitVec 16) (k : Nat) : BitVec.ofNat 64 (imm.toNat * 2 ^ k) = imm.setWidth 64 <<< k := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
theorem a_bitMask (k i : Nat) : (bitMask k).getLsbD i = (decide (i < 64) && decide (i < k)) := by simp [bitMask, BitVec.getLsbD_ofNat]
theorem a_updX {v v' : W} (h : d ≠ 31 → v = v') : updX reg d v = updX reg d v' := by unfold updX; split; rfl; rw [h ‹_›]
theorem xMovW (d : BitVec 5) (sf : Bool) (op : MoveWideOp) (imm : BitVec 16) (h : Nat) :
    Body (execute_aarch64_instrs_integer_ins_ext_insert_movewide d.toNat (width sf) imm op (16 * h)) [] (.movw (aMov op) sf d.toNat imm.toNat h) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  have a := a_movImm 0xffff#16 (16 * h)
  rw [a_movImm, show 0xffff * 2 ^ (16 * h) = (0xffff#16).toNat * 2 ^ (16 * h) from rfl, a_movImm] at h1
  generalize hp : 16 * h = p at *
  cases op <;> simp only [aMov, ours, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, or_false, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.ite_none_left_eq_some, Option.some.injEq, not_or] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    have b : ((p : Int) + 15).toNat - p + 1 = 16 := by omega
    sail_run [b]
    post_plain
    ours_simp
    refine (a_updX fun h31 => ?_).symm ▸ hr.setX d.isLt rfl
    try rw [hr.x _ (by omega)]
    generalize X σ d.toNat = x
    ext i hi
    simp only [tr, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.getLsbD_or, getLsbD_update, a_bitMask,
      BitVec.getLsbD_zero, show 0xffff#16 = BitVec.allOnes 16 from rfl, BitVec.getLsbD_allOnes]
    grind
theorem a_pos : ∀ hw : BitVec 2, (hw +++ 0#4).toNat = 16 * hw.toNat := by decide
theorem moveOf_eq : ∀ x, moveOf x = aMov (aMovOp x) := by decide
theorem movW (Rd : BitVec 5) (imm : BitVec 16) (hw opc : BitVec 2) (sf : BitVec 1) (ok : (opc != 1#2 && (sf == 1#1 || hw.extractLsb' 1 1 == 0#1)) = true) :
    Body (decode_movz_aarch64_instrs_integer_ins_ext_insert_movewide Rd imm hw opc sf) [] (.movw (moveOf opc) (sf == 1#1) Rd.toNat imm.toNat hw.toNat) none := by
  simp only [moveOf_eq] at *
  refine .via (xMovW _ _ _ _ _) fun σ c _ Q q => ?_
  rw [← a_pos] at q
  rcases bv1 sf with rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp at ok <;> sail_run [*] until [execute_aarch64_instrs_integer_ins_ext_insert_movewide] <;> exact q

end SailArm
