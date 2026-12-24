import SailX86.Flags
/-! # The eight operations of arithmetic and their flags, at 8, 32 and 64 bits -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
def aluMn : ALUOp → SMn
  | .ALU_ADD => .add | .ALU_OR => .or | .ALU_ADC => .adc | .ALU_SBB => .sbb | .ALU_AND => .and | .ALU_SUB => .sub | .ALU_XOR => .xor | .ALU_CMP => .cmp
def aluF (o : ALUOp) (w : Nat) (a b : E) : E × List (Loc × E) := match o with
  | .ALU_ADD => let v := E.add a b; (v, addFlags w a b (.c 0) v)
  | .ALU_ADC => let v := E.op .adc a b (.reg .cf); (v, addFlags w a b (.reg .cf) v)
  | .ALU_SUB | .ALU_CMP => let v := E.sub a b; (v, subFlags w a b (.c 0) v)
  | .ALU_SBB => let v := E.op .sbb a b (.reg .cf); (v, subFlags w a b (.reg .cf) v)
  | .ALU_AND => let v := E.and a b; (v, logicFlags w v)
  | .ALU_OR => let v := E.or a b; (v, logicFlags w v)
  | .ALU_XOR => let v := E.xor a b; (v, logicFlags w v)
theorem sem_alu (o d s) : semS (aluMn o) [d, s] = binary d s (!(o == .ALU_CMP)) (aluF o) := by cases o <;> rfl
def aluV (o : ALUOp) (x y : BitVec w) (c : BitVec 1) : BitVec w := match o with
  | .ALU_ADD => x + y | .ALU_ADC => x + (y + c.setWidth w) | .ALU_SUB | .ALU_CMP => x - y | .ALU_SBB => x - y - c.setWidth w
  | .ALU_AND => x &&& y | .ALU_OR => x ||| y | .ALU_XOR => x ^^^ y
def aluC (o : ALUOp) (x y : BitVec w) (c : BitVec 1) : W × W := let a := x.setWidth 64; let b := y.setWidth 64; match o with
  | .ALU_ADD => (Op.eval (.carry w) a b 0, Op.eval (.ovfAdd w) a b 0) | .ALU_ADC => (Op.eval (.carry w) a b (c.setWidth 64), Op.eval (.ovfAdd w) a b (c.setWidth 64))
  | .ALU_SUB | .ALU_CMP => (Op.eval (.borrow w) a b 0, Op.eval (.ovfSub w) a b 0) | .ALU_SBB => (Op.eval (.borrow w) a b (c.setWidth 64), Op.eval (.ovfSub w) a b (c.setWidth 64))
  | _ => (0, 0)
def SZ (v : BitVec w) (sf zf : BitVec 1) : Prop := zf.setWidth 64 = Op.eval .eqz (v.setWidth 64) 0 0 ∧ sf = v.extractLsb' (w - 1) 1
def isW (w : Nat) : Prop := w = 8 ∨ w = 32 ∨ w = 64
theorem al_app (a : BitVec n) : @BitVec.toNat (no_index (1 + n)) (@HAppend.hAppend _ _ (no_index (BitVec (1 + n))) _ 0#1 a) = a.toNat := by rw [BitVec.toNat_append]; simp
theorem al_sval (x : BitVec w) (h : w ≤ 64) : W.sval (x.setWidth 64) w = x.toInt := by
  have : x.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h)
  simp only [W.sval, BitVec.toNat_setWidth, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt x.isLt, BitVec.toInt_eq_toNat_cond]
theorem al_sx8 (x : BitVec 8) : (x.signExtend 9).toNat = x.toNat + if 2 * x.toNat < 2 ^ 8 then 0 else 2 ^ 8 := by
  have := x.isLt; rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide]; split <;> split <;> simp at * <;> omega
theorem al_sx32 (x : BitVec 32) : (x.signExtend 33).toNat = x.toNat + if 2 * x.toNat < 2 ^ 32 then 0 else 2 ^ 32 := by
  have := x.isLt; rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide]; split <;> split <;> simp at * <;> omega
theorem al_sx64 (x : BitVec 64) : (x.signExtend 65).toNat = x.toNat + if 2 * x.toNat < 2 ^ 64 then 0 else 2 ^ 64 := by
  have := x.isLt; rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide]; split <;> split <;> simp at * <;> omega
macro "al_tac" : tactic => `(tactic| (
  simp (disch := omega) only [aluC, Op.eval, W.ofBool, al_sval, BitVec.toInt_eq_toNat_cond, bit_ite, al_app, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    al_sx8, al_sx32, al_sx64, BitVec.ofNat_eq_ofNat]
  repeat' split
  all_goals first | decide | (exfalso; simp at *; omega)))
theorem al_cfAdd8 (x y : BitVec 8) (c : BitVec 1) : ((@HAdd.hAdd (BitVec 9) (BitVec 9) _ _ (0#1 ++ x) (0#1 ++ y)).extractLsb' 8 1).setWidth 64 = (aluC .ALU_ADD x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfAdc8 (x y : BitVec 8) (c : BitVec 1) : ((@HAdd.hAdd (BitVec 9) (BitVec 9) _ _ (@HAdd.hAdd (BitVec 9) (BitVec 9) _ _ (0#1 ++ x) (0#1 ++ y)) (c.setWidth 9)).extractLsb' 8 1).setWidth 64 = (aluC .ALU_ADC x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfSub8 (x y : BitVec 8) (c : BitVec 1) : ((@HSub.hSub (BitVec 9) (BitVec 9) _ _ (0#1 ++ x) (0#1 ++ y)).extractLsb' 8 1).setWidth 64 = (aluC .ALU_SUB x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfSbb8 (x y : BitVec 8) (c : BitVec 1) : ((@HSub.hSub (BitVec 9) (BitVec 9) _ _ (@HSub.hSub (BitVec 9) (BitVec 9) _ _ (0#1 ++ x) (0#1 ++ y)) (c.setWidth 9)).extractLsb' 8 1).setWidth 64 = (aluC .ALU_SBB x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofAdd8 (x y : BitVec 8) (c : BitVec 1) : (~~~(x.extractLsb' 7 1 ^^^ y.extractLsb' 7 1) &&& ((x + y).extractLsb' 7 1 ^^^ x.extractLsb' 7 1)).setWidth 64 = (aluC .ALU_ADD x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofSub8 (x y : BitVec 8) (c : BitVec 1) : ((x.extractLsb' 7 1 ^^^ y.extractLsb' 7 1) &&& ((x - y).extractLsb' 7 1 ^^^ x.extractLsb' 7 1)).setWidth 64 = (aluC .ALU_SUB x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofAdc8 (x y : BitVec 8) (c : BitVec 1) : ((x.signExtend 9 + (y.signExtend 9 + c.setWidth 9)).extractLsb' 8 1 ^^^ (x.signExtend 9 + (y.signExtend 9 + c.setWidth 9)).extractLsb' 7 1).setWidth 64 = (aluC .ALU_ADC x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofSbb8 (x y : BitVec 8) (c : BitVec 1) : ((x.signExtend 9 - y.signExtend 9 - c.setWidth 9).extractLsb' 8 1 ^^^ (x.signExtend 9 - y.signExtend 9 - c.setWidth 9).extractLsb' 7 1).setWidth 64 = (aluC .ALU_SBB x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfAdd32 (x y : BitVec 32) (c : BitVec 1) : ((@HAdd.hAdd (BitVec 33) (BitVec 33) _ _ (0#1 ++ x) (0#1 ++ y)).extractLsb' 32 1).setWidth 64 = (aluC .ALU_ADD x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfAdc32 (x y : BitVec 32) (c : BitVec 1) : ((@HAdd.hAdd (BitVec 33) (BitVec 33) _ _ (@HAdd.hAdd (BitVec 33) (BitVec 33) _ _ (0#1 ++ x) (0#1 ++ y)) (c.setWidth 33)).extractLsb' 32 1).setWidth 64 = (aluC .ALU_ADC x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfSub32 (x y : BitVec 32) (c : BitVec 1) : ((@HSub.hSub (BitVec 33) (BitVec 33) _ _ (0#1 ++ x) (0#1 ++ y)).extractLsb' 32 1).setWidth 64 = (aluC .ALU_SUB x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfSbb32 (x y : BitVec 32) (c : BitVec 1) : ((@HSub.hSub (BitVec 33) (BitVec 33) _ _ (@HSub.hSub (BitVec 33) (BitVec 33) _ _ (0#1 ++ x) (0#1 ++ y)) (c.setWidth 33)).extractLsb' 32 1).setWidth 64 = (aluC .ALU_SBB x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofAdd32 (x y : BitVec 32) (c : BitVec 1) : (~~~(x.extractLsb' 31 1 ^^^ y.extractLsb' 31 1) &&& ((x + y).extractLsb' 31 1 ^^^ x.extractLsb' 31 1)).setWidth 64 = (aluC .ALU_ADD x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofSub32 (x y : BitVec 32) (c : BitVec 1) : ((x.extractLsb' 31 1 ^^^ y.extractLsb' 31 1) &&& ((x - y).extractLsb' 31 1 ^^^ x.extractLsb' 31 1)).setWidth 64 = (aluC .ALU_SUB x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofAdc32 (x y : BitVec 32) (c : BitVec 1) : ((x.signExtend 33 + (y.signExtend 33 + c.setWidth 33)).extractLsb' 32 1 ^^^ (x.signExtend 33 + (y.signExtend 33 + c.setWidth 33)).extractLsb' 31 1).setWidth 64 = (aluC .ALU_ADC x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofSbb32 (x y : BitVec 32) (c : BitVec 1) : ((x.signExtend 33 - y.signExtend 33 - c.setWidth 33).extractLsb' 32 1 ^^^ (x.signExtend 33 - y.signExtend 33 - c.setWidth 33).extractLsb' 31 1).setWidth 64 = (aluC .ALU_SBB x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfAdd64 (x y : BitVec 64) (c : BitVec 1) : ((@HAdd.hAdd (BitVec 65) (BitVec 65) _ _ (0#1 ++ x) (0#1 ++ y)).extractLsb' 64 1).setWidth 64 = (aluC .ALU_ADD x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfAdc64 (x y : BitVec 64) (c : BitVec 1) : ((@HAdd.hAdd (BitVec 65) (BitVec 65) _ _ (@HAdd.hAdd (BitVec 65) (BitVec 65) _ _ (0#1 ++ x) (0#1 ++ y)) (c.setWidth 65)).extractLsb' 64 1).setWidth 64 = (aluC .ALU_ADC x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfSub64 (x y : BitVec 64) (c : BitVec 1) : ((@HSub.hSub (BitVec 65) (BitVec 65) _ _ (0#1 ++ x) (0#1 ++ y)).extractLsb' 64 1).setWidth 64 = (aluC .ALU_SUB x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_cfSbb64 (x y : BitVec 64) (c : BitVec 1) : ((@HSub.hSub (BitVec 65) (BitVec 65) _ _ (@HSub.hSub (BitVec 65) (BitVec 65) _ _ (0#1 ++ x) (0#1 ++ y)) (c.setWidth 65)).extractLsb' 64 1).setWidth 64 = (aluC .ALU_SBB x y c).1 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofAdd64 (x y : BitVec 64) (c : BitVec 1) : (~~~(x.extractLsb' 63 1 ^^^ y.extractLsb' 63 1) &&& ((x + y).extractLsb' 63 1 ^^^ x.extractLsb' 63 1)).setWidth 64 = (aluC .ALU_ADD x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofSub64 (x y : BitVec 64) (c : BitVec 1) : ((x.extractLsb' 63 1 ^^^ y.extractLsb' 63 1) &&& ((x - y).extractLsb' 63 1 ^^^ x.extractLsb' 63 1)).setWidth 64 = (aluC .ALU_SUB x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofAdc64 (x y : BitVec 64) (c : BitVec 1) : ((x.signExtend 65 + (y.signExtend 65 + c.setWidth 65)).extractLsb' 64 1 ^^^ (x.signExtend 65 + (y.signExtend 65 + c.setWidth 65)).extractLsb' 63 1).setWidth 64 = (aluC .ALU_ADC x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
theorem al_ofSbb64 (x y : BitVec 64) (c : BitVec 1) : ((x.signExtend 65 - y.signExtend 65 - c.setWidth 65).extractLsb' 64 1 ^^^ (x.signExtend 65 - y.signExtend 65 - c.setWidth 65).extractLsb' 63 1).setWidth 64 = (aluC .ALU_SBB x y c).2 := by
  have := x.isLt; have := y.isLt; have := c.isLt; al_tac
macro "al_flag" : tactic => `(tactic| with_reducible_and_instances first | exact al_cfAdd8 _ _ _ | exact al_cfAdc8 _ _ _ | exact al_cfSub8 _ _ _ | exact al_cfSbb8 _ _ _ | exact al_ofAdd8 _ _ _ | exact al_ofSub8 _ _ _ | exact al_ofAdc8 _ _ _ | exact al_ofSbb8 _ _ _ | exact al_cfAdd32 _ _ _ | exact al_cfAdc32 _ _ _ | exact al_cfSub32 _ _ _ | exact al_cfSbb32 _ _ _ | exact al_ofAdd32 _ _ _ | exact al_ofSub32 _ _ _ | exact al_ofAdc32 _ _ _ | exact al_ofSbb32 _ _ _ | exact al_cfAdd64 _ _ _ | exact al_cfAdc64 _ _ _ | exact al_cfSub64 _ _ _ | exact al_cfSbb64 _ _ _ | exact al_ofAdd64 _ _ _ | exact al_ofSub64 _ _ _ | exact al_ofAdc64 _ _ _ | exact al_ofSbb64 _ _ _)
theorem szp_spec {v : BitVec w} (t : Total σ) (hw : isW w) (q : ∀ sf zf pf, SZ v sf zf → Q () (set (set (set σ SF sf) ZF zf) PF pf)) : WP (update_SF_ZF_PF v) σ Q F := by
  rcases hw with rfl | rfl | rfl <;> sail_run <;> refine q _ _ _ ⟨?_, rfl⟩ <;> have := v.isLt
  all_goals
    simp only [Op.eval, W.ofBool, bit_ite, BitVec.toNat_sub, al_app, BitVec.toNat_ofNat, ← BitVec.toNat_inj, BitVec.toNat_setWidth, decide_eq_true_eq]
    repeat' split
    all_goals first | rfl | (exfalso; simp at *; omega)
def Fl (o : ALUOp) (x y : BitVec w) (c cf of sf zf : BitVec 1) : Prop := cf.setWidth 64 = (aluC o x y c).1 ∧ of.setWidth 64 = (aluC o x y c).2 ∧ SZ (aluV o x y c) sf zf
theorem al_zero : (0#1).setWidth 64 = 0 := rfl
theorem alu_spec {x y : BitVec w} (t : Total σ) (hw : isW w)
    (q : ∀ cf of af sf zf pf, Fl o x y (get σ CF) cf of sf zf → Q (aluV o x y (get σ CF), !(o == .ALU_CMP)) (set (set (set (set (set (set σ CF cf) OF of) AF af) SF sf) ZF zf) PF pf)) :
    WP (alu_compute o x y w) σ Q F := by
  have hw' := hw
  generalize hc : get σ CF = c at q
  have := x.isLt; have := y.isLt; have := c.isLt
  rcases hw with rfl | rfl | rfl <;> cases o <;> sail_run [hc] using [szp_spec] <;> refine q _ _ _ _ _ _ ⟨?_, ?_, ‹_›⟩ <;> (try rw [show aluC .ALU_CMP x y c = aluC .ALU_SUB x y c from rfl]) <;>
    first | al_flag | exact al_zero | ((first | rw [← al_cfAdc8] | rw [← al_cfSbb8] | rw [← al_cfAdc32] | rw [← al_cfSbb32] | rw [← al_cfAdc64] | rw [← al_cfSbb64]); rfl)
theorem sz_vals {v : BitVec w} {e : E} (hw : isW w) (h : SZ v sf zf) (ev : (e.eval sym nx reg ld).setWidth w = v) :
    (zs w e).map (fun p => (p.1, p.2.eval sym nx reg ld)) = [(Loc.zf, zf.setWidth 64), (Loc.sf, sf.setWidth 64)] := by
  have l : w ≤ 64 ∧ 0 < w := by unfold isW at hw; omega
  simp (disch := omega) only [zs, List.map, ours, tr, ev, h.1, h.2]; rw [← ev, slice_wide _ (by omega)]
theorem al_narrow (x y : BitVec w) (c : BitVec 1) (h : w ≤ 64) : (x.setWidth 64 + y.setWidth 64).setWidth w = x + y ∧ (x.setWidth 64 - y.setWidth 64).setWidth w = x - y ∧
    (x.setWidth 64 + y.setWidth 64 + c.setWidth 64).setWidth w = x + (y + c.setWidth w) ∧ (x.setWidth 64 - y.setWidth 64 - c.setWidth 64).setWidth w = x - y - c.setWidth w := by
  have s (a b : W) : (a - b).setWidth w = a.setWidth w - b.setWidth w := by rw [BitVec.eq_sub_iff_add_eq, ← BitVec.setWidth_add _ _ h, BitVec.sub_add_cancel]
  simp [s, BitVec.setWidth_add, h, BitVec.add_assoc]
theorem alu_val {x y : BitVec w} {a b : E} (hw : isW w) (ea : a.eval sym nx reg ld = x.setWidth 64) (eb : b.eval sym nx reg ld = y.setWidth 64) (ec : reg Loc.cf = c.setWidth 64) :
    ((aluF o w a b).1.eval sym nx reg ld).setWidth w = aluV o x y c := by
  have l : w ≤ 64 := by unfold isW at hw; omega
  cases o <;> simp only [aluF, aluV, ours, ea, eb, ec, adc_eq, al_narrow _ _ c l] <;> simp [l]
theorem alu_flags {x y : BitVec w} {a b : E} (h : Fl o x y c cf of sf zf) (hw : isW w) (ea : a.eval sym nx reg ld = x.setWidth 64) (eb : b.eval sym nx reg ld = y.setWidth 64) (ec : reg Loc.cf = c.setWidth 64) :
    (aluF o w a b).2.map (fun p => (p.1, p.2.eval sym nx reg ld)) = [(Loc.cf, cf.setWidth 64), (Loc.of, of.setWidth 64), (Loc.zf, zf.setWidth 64), (Loc.sf, sf.setWidth 64)] := by
  have v := sz_vals hw h.2.2 (alu_val (o := o) hw ea eb ec)
  rw [h.1, h.2.1, ← v]
  cases o <;> simp only [aluF, aluC, addFlags, subFlags, logicFlags, List.map, ours, ea, eb, ec]

end SailX86
