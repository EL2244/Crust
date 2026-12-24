import Isa.Run
import SailX86.Attr2
/-! # Steps of our model, evaluated -/
namespace SailX86
open Isa Isa.Core Isa.X86 Isa.A64

def upd (reg : Loc → W) (l : Loc) (v : W) : Loc → W := fun x => if x = l then v else reg x
def updX (reg : Loc → W) (d : Nat) (v : W) : Loc → W := if d = 31 then reg else upd reg (xLoc d) v
def updV (reg : Loc → W) (d : Nat) (lo hi : W) : Loc → W := upd (upd (upd (upd reg (Loc.v d 0) lo) (Loc.v d 1) hi) (Loc.v d 2) 0) (Loc.v d 3) 0
@[ours] theorem setAll_nil : setAll reg [] = reg := rfl
@[ours] theorem setAll_cons : setAll reg ((l, v) :: r) = setAll (upd reg l v) r := rfl
@[ours] theorem setAll_append : setAll reg (a ++ b) = setAll (setAll reg a) b := by
  induction a generalizing reg with
  | nil => rfl
  | cons x r ih => exact ih

def rdE (w n : Nat) : E := if n = 31 then .c 0 else (E.reg (xLoc n)).trunc w
def wrL (w d : Nat) (v : E) : List (Loc × E) := if d = 31 then [] else [(xLoc d, v.trunc w)]
theorem rd_eq {n : Nat} (h : n < 32) : rd w n = some (rdE w n) := by
  unfold rd rdE; by_cases e : n = 31 <;> simp [e, show n ≠ 32 by omega, show n ≠ 31 → n < 31 by omega]
theorem wr_eq {d : Nat} (h : d < 32) : wr w d v = some (wrL w d v) := by
  unfold wr wrL; by_cases e : d = 31 <;> simp [e, show d ≠ 32 by omega, show d ≠ 31 → d < 31 by omega]
@[ours] theorem rd_bv (n : BitVec 5) : rd w n.toNat = some (rdE w n.toNat) := rd_eq n.isLt
@[ours] theorem wr_bv (n : BitVec 5) : wr w n.toNat v = some (wrL w n.toNat v) := wr_eq n.isLt
@[ours] theorem rd_sp : rd w 32 = some ((E.reg spLoc).trunc w) := rfl
@[ours] theorem wr_sp : wr 64 32 v = some [(spLoc, v)] := rfl
@[ours] theorem ne32 (n : BitVec 5) : (n.toNat = 32) = False := eq_false (by have := n.isLt; omega)
@[ours] theorem lt32 (n : BitVec 5) : (n.toNat < 32) = True := eq_true n.isLt
@[ours] theorem le32 (n : BitVec 5) : (32 ≤ n.toNat) = False := eq_false (by have := n.isLt; omega)
/-- a field that names a register or, as 31, the stack pointer -/
def orSp (n : BitVec 5) : Nat := if n.toNat = 31 then 32 else n.toNat

theorem slice0 (x : BitVec n) : x.extractLsb' 0 k = x.setWidth k := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi]
/-- the low w bits -/
def tr (w : Nat) (x : W) : W := (x.setWidth w).setWidth 64
@[ours] theorem ext_eq (x : W) (lo len : Nat) : x.ext lo len = (x.extractLsb' lo len).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; simp [W.ext]
@[ours] theorem tr64 : tr 64 x = x := by simp [tr]
@[ours] theorem eval_trunc (h : w ≤ 64) : (E.trunc a w).eval sym nx reg ld = tr w (a.eval sym nx reg ld) := by
  unfold E.trunc; split
  · simp [E.ext, E.op1, E.eval, Op.eval, ext_eq, tr, slice0]
  · rw [show w = 64 by omega, tr64]
@[ours] theorem setAll_wrL (h : w ≤ 64) : setAll reg ((wrL w d v).map fun p => (p.1, E.eval sym nx r ld p.2)) = updX reg d (tr w (v.eval sym nx r ld)) := by
  unfold wrL updX; split
  · rfl
  · simp only [List.map, eval_trunc h]; rfl
@[ours] theorem setAll_vset128 : setAll reg ((vset d 128 f).map fun p => (p.1, E.eval sym nx r ld p.2)) = updV reg d ((f 0).eval sym nx r ld) ((f 1).eval sym nx r ld) := rfl
@[ours] theorem setAll_vset64 : setAll reg ((vset d 64 f).map fun p => (p.1, E.eval sym nx r ld p.2)) = updV reg d ((f 0).eval sym nx r ld) 0 := rfl

@[ours] theorem eval_c : (E.c v).eval sym nx reg ld = v := rfl
@[ours] theorem eval_nat : (E.nat v).eval sym nx reg ld = BitVec.ofNat 64 v := rfl
@[ours] theorem eval_reg : (E.reg l).eval sym nx reg ld = reg l := rfl
@[ours] theorem eval_m : (E.m i).eval sym nx reg ld = ld i := rfl
@[ours] theorem eval_sym : (E.sym s).eval sym nx reg ld = sym s := rfl
@[ours] theorem eval_next : E.next.eval sym nx reg ld = nx := rfl
@[ours] theorem eval_op : (E.op o a b c).eval sym nx reg ld = o.eval (a.eval sym nx reg ld) (b.eval sym nx reg ld) (c.eval sym nx reg ld) := rfl
@[ours] theorem eval_op1 : (E.op1 o a).eval sym nx reg ld = o.eval (a.eval sym nx reg ld) 0 0 := rfl
@[ours] theorem eval_op2 : (E.op2 o a b).eval sym nx reg ld = o.eval (a.eval sym nx reg ld) (b.eval sym nx reg ld) 0 := rfl
@[ours] theorem eval_add : (E.add a b).eval sym nx reg ld = a.eval sym nx reg ld + b.eval sym nx reg ld := rfl
@[ours] theorem eval_sub : (E.sub a b).eval sym nx reg ld = a.eval sym nx reg ld - b.eval sym nx reg ld := rfl
@[ours] theorem eval_and : (E.and a b).eval sym nx reg ld = a.eval sym nx reg ld &&& b.eval sym nx reg ld := rfl
@[ours] theorem eval_or : (E.or a b).eval sym nx reg ld = a.eval sym nx reg ld ||| b.eval sym nx reg ld := rfl
@[ours] theorem eval_xor : (E.xor a b).eval sym nx reg ld = a.eval sym nx reg ld ^^^ b.eval sym nx reg ld := rfl
@[ours] theorem eval_not : (E.not a).eval sym nx reg ld = ~~~ a.eval sym nx reg ld := BitVec.xor_allOnes
@[ours] theorem eval_ext : (E.ext a lo n).eval sym nx reg ld = ((a.eval sym nx reg ld).extractLsb' lo n).setWidth 64 := ext_eq ..
@[ours] theorem eval_mux : (E.mux c a b).eval sym nx reg ld = if c.eval sym nx reg ld = 0 then b.eval sym nx reg ld else a.eval sym nx reg ld := rfl
theorem shl_nat (x : W) (h : k < 2 ^ 64) : Op.eval .shl x (BitVec.ofNat 64 k) c = x <<< k := by
  simp only [Op.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; split
  · rfl
  · exact (BitVec.shiftLeft_eq_zero (by omega)).symm
theorem shr_nat (x : W) (h : k < 2 ^ 64) : Op.eval .shr x (BitVec.ofNat 64 k) c = x >>> k := by
  simp only [Op.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; split
  · rfl
  · exact (BitVec.ushiftRight_eq_zero (by omega)).symm
@[ours] theorem eval_shl (h : k < 2 ^ 64) : (E.shl a k).eval sym nx reg ld = a.eval sym nx reg ld <<< k := shl_nat _ h
@[ours] theorem eval_shr (h : k < 2 ^ 64) : (E.shr a k).eval sym nx reg ld = a.eval sym nx reg ld >>> k := shr_nat _ h
theorem sext_eq (x : W) (w : Nat) : Op.eval (.sext w) x b c = (x.setWidth w).signExtend 64 := by
  simp only [Op.eval, W.sval, BitVec.signExtend, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
@[ours] theorem eval_sext (h : w ≤ 64) : (E.sext a w).eval sym nx reg ld = ((a.eval sym nx reg ld).setWidth w).signExtend 64 := by
  unfold E.sext; split
  · exact sext_eq ..
  · rw [show w = 64 by omega]; simp
@[ours] theorem eval_flagNot : (A64.flagNot a).eval sym nx reg ld = W.ofBool (a.eval sym nx reg ld = 0#64) := by
  simp only [A64.flagNot, ours, Op.eval]; congr 1; simp [← BitVec.toNat_inj]

@[ours] theorem eval_ite {c : Prop} [Decidable c] : E.eval sym nx reg ld (if c then a else b) = if c then a.eval sym nx reg ld else b.eval sym nx reg ld := by split <;> rfl

/-! ## Steps -/

theorem step_plain {sets : List (Loc × E)} (h : Micro.step { sets } sym nx u s = some (s', e)) :
    s' = ⟨setAll s.reg (sets.map fun p => (p.1, p.2.eval sym nx s.reg fun _ => 0)), s.mem, nx⟩ ∧ e = ⟨s.rip, 0, 0, false, []⟩ := by
  simpa [Micro.step, eq_comm] using h
theorem step_req {sets : List (Loc × E)} (h : Micro.step { sets, require } sym nx u s = some (s', e)) :
    s' = ⟨setAll s.reg (sets.map fun p => (p.1, p.2.eval sym nx s.reg fun _ => 0)), s.mem, nx⟩ ∧ e = ⟨s.rip, 0, 0, false, []⟩ ∧
    ∀ r ∈ require, r.eval sym nx s.reg (fun _ => 0) ≠ 0 := by
  simp [Micro.step] at h; exact ⟨h.2.1.symm, h.2.2.symm, h.1⟩
theorem step_jump {sets : List (Loc × E)} (h : Micro.step { sets, next := .jump t } sym nx u s = some (s', e)) :
    s' = ⟨setAll s.reg (sets.map fun p => (p.1, p.2.eval sym nx s.reg fun _ => 0)), s.mem, t.eval sym nx s.reg fun _ => 0⟩ ∧ e = ⟨s.rip, 0, 0, false, []⟩ := by
  simpa [Micro.step, eq_comm] using h
theorem step_branch (h : Micro.step { next := .branch c t } sym nx u s = some (s', e)) :
    s' = ⟨s.reg, s.mem, if c.eval sym nx s.reg (fun _ => 0) = 0 then nx else t.eval sym nx s.reg fun _ => 0⟩ ∧ e = ⟨s.rip, 0, 0, false, []⟩ := by
  simpa [Micro.step, eq_comm, setAll] using h
theorem step_load {sets : List (Loc × E)} (h : Micro.step { acc := some { addr, size, load := true }, sets, require } sym nx u s = some (s', e)) :
    ∃ a, a = addr.eval sym nx s.reg (fun _ => 0) ∧ s' = ⟨setAll s.reg (sets.map fun p => (p.1, p.2.eval sym nx s.reg (s.mem.word a size))), s.mem, nx⟩ ∧
    e = ⟨s.rip, a, size, false, []⟩ ∧ ∀ r ∈ require, r.eval sym nx s.reg (s.mem.word a size) ≠ 0 := by
  simp [Micro.step, Nat.mod_one] at h; exact ⟨_, rfl, h.2.1.symm, h.2.2.symm, h.1⟩
theorem step_store {sets : List (Loc × E)} (h : Micro.step { acc := some { addr, size, store := x :: xs }, sets, require } sym nx u s = some (s', e)) :
    ∃ a, a = addr.eval sym nx s.reg (fun _ => 0) ∧ s' = ⟨setAll s.reg (sets.map fun p => (p.1, p.2.eval sym nx s.reg fun _ => 0)),
      s.mem.write a size ((x :: xs).map (E.eval sym nx s.reg fun _ => 0)), nx⟩ ∧
    e = ⟨s.rip, a, size, true, []⟩ ∧ ∀ r ∈ require, r.eval sym nx s.reg (fun _ => 0) ≠ 0 := by
  simp [Micro.step, Nat.mod_one] at h; exact ⟨_, rfl, h.2.1.symm, h.2.2.symm, h.1⟩

/-! ## Vectors -/

def isEsize (k : Nat) : Prop := k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64
/-- Lane l of z is what pack makes of f, if the elements of z are the values of f. -/
theorem eval_pack {z : BitVec n} (hk : isEsize k) (l : Nat) (h : ∀ j, l * (64 / k) ≤ j → j < (l + 1) * (64 / k) → ((f j).eval sym nx reg ld).setWidth k = z.extractLsb' (j * k) k) :
    (pack k f l).eval sym nx reg ld = z.extractLsb' (l * 64) 64 := by
  have t (j) (w) (hw : w < 64) : tr w j = (j.setWidth w).setWidth 64 := rfl
  rcases hk with rfl | rfl | rfl | rfl
  iterate 3
    simp (disch := omega) only [pack, Nat.reduceBEq, Bool.false_eq_true, if_false, Nat.reduceDiv, List.range, List.range.loop, List.map, orAll, ours, t, h]
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro c; repeat' rcases c with c | c
      all_goals (obtain ⟨a, b, c, d⟩ := c; rw [← d]; congr 1; omega)
    · intro c
      have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
      repeat' rcases this with this | this
      all_goals repeat first | (refine ⟨by omega, by omega, by omega, ?_⟩; rw [← c]; congr 1; omega) | (refine .inl ⟨by omega, by omega, by omega, ?_⟩; rw [← c]; congr 1; omega) | refine .inr ?_
  simpa [pack] using h l (by omega) (by omega)

end SailX86
