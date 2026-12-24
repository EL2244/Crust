import SailArm.Ours
import SailArm.Arith
/-! # Tactics for bodies; sums and flags -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

variable {T : Setup}

set_option hygiene false in
/-- Opens a goal Body m fs i off. -/
macro "open_body" : tactic => `(tactic| intro s s' e μ ops sym u L h1 h2)
set_option hygiene false in
/-- h1 is a conjunction that ends in .. = μ -/
macro "take_sem" : tactic => `(tactic| ((repeat first | (have hh := And.left h1; replace h1 := And.right h1) | (refine Exists.elim h1 ?_; clear h1; intro _ h1)); subst h1; try dsimp only [A64.Reg] at *))
set_option hygiene false in
/-- Opens a goal Does m fs s s' e. -/
macro "open_does" : tactic => `(tactic| (
  clear h2
  intro T σ M F A B
  dsimp only at B
  have hs := M.sys; have hr := M.regs; have hm := M.mem; have hpc := M.pc; have htk := M.taken; have hc := hs.toCfg; have ht := hc.toTotal
  have k0 : Keeps T σ σ := .refl
  have s0 : Same T σ σ := .refl))
/-- Touched, for no access or for loads from consecutive addresses -/
macro "touched" : tactic => `(tactic| (unfold Touched; simp (disch := first | rfl | (simp only [BitVec.add_assoc]; rfl)) only [sail_simp, span_zero, List.append_nil, List.append_assoc, span_append', Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul]))
/-- Post for an instruction that neither stores nor branches: the registers are left. -/
macro "post_plain" : tactic => `(tactic| (
  intros
  sail_closed
  refine ⟨by sail_inv, by sail_inv, by sail_inv, ?_, by sail_inv, fun _ _ => by simp only [sail_simp], by simp only [sail_simp, ‹get _ __BranchTaken = false›, ‹get _ _PC = _›], by touched⟩
  try simp only [set_set]))
theorem Body.via (b : Body m' fs i off) (h : ∀ {T : Setup} σ, Cfg σ → (∀ f ∈ fs, f.holds T σ) → ∀ Q, WP m' σ Q never → WP m σ Q never) : Body m fs i off :=
  fun _ _ _ _ _ _ _ L x y T σ M F A B => h σ M.sys.toCfg F _ (b _ _ _ _ _ _ _ L x y T σ M F A B)
theorem width_cases (sf : Bool) : width sf = 32 ∨ width sf = 64 := by cases sf <;> simp [width]
theorem bv1 (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide
theorem bv2 (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by revert x; decide
theorem bv3 (x : BitVec 3) : x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by revert x; decide
theorem tr_eq (x : W) : tr w x = (x.setWidth w).setWidth 64 := rfl

theorem sval_wide (x : BitVec w) (h : w ≤ 64) : W.sval (x.setWidth 64) w = x.toInt := by
  have := x.isLt
  have : x.toNat % 2 ^ 64 = x.toNat := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) h))
  simp only [W.sval, BitVec.toNat_setWidth, this, Nat.mod_eq_of_lt x.isLt, BitVec.toInt_eq_toNat_cond]
theorem ofBool_congr {a b : Bool} (h : a = true ↔ b = true) : W.ofBool a = W.ofBool b := by rw [Bool.eq_iff_iff.2 h]
theorem nz_flags {x : BitVec w} {v : W} (hw : w = 32 ∨ w = 64) (hv : v.setWidth w = x) :
    (v.extractLsb' (w - 1) 1).setWidth 64 = (x.extractLsb' (w - 1) 1).setWidth 64 ∧ Op.eval .eqz (tr w v) 0 0 = W.ofBool (x = 0#w) := by
  subst hv; refine ⟨?_, ofBool_congr ?_⟩
  · congr 1; ext i hi; rcases hw with rfl | rfl <;> simp [← BitVec.getLsbD_eq_getElem, show i = 0 by omega]
  · rcases hw with rfl | rfl <;> simp [tr, ← BitVec.toNat_inj] <;> omega
theorem add_flags {x y : BitVec w} {c : BitVec 1} {cw v : W} (hw : w = 32 ∨ w = 64) (hc : cw.toNat % 2 = c.toNat) (hv : v.setWidth w = x + y + c.setWidth w) :
    (v.extractLsb' (w - 1) 1).setWidth 64 = ((AddWithCarry x y c).2.extractLsb' 3 1).setWidth 64 ∧
    Op.eval .eqz (tr w v) 0 0 = ((AddWithCarry x y c).2.extractLsb' 2 1).setWidth 64 ∧
    Op.eval (.carry w) (x.setWidth 64) (y.setWidth 64) cw = ((AddWithCarry x y c).2.extractLsb' 1 1).setWidth 64 ∧
    Op.eval (.ovfAdd w) (x.setWidth 64) (y.setWidth 64) cw = ((AddWithCarry x y c).2.extractLsb' 0 1).setWidth 64 := by
  obtain ⟨a, b, d, e⟩ := awc_flags x y c (by omega)
  simp only [a, b, d, e, bit_wide, nz_flags hw hv, true_and]
  have := x.isLt; have := y.isLt; have := c.isLt
  simp only [Op.eval, sval_wide _ (show w ≤ 64 by omega), hc]
  constructor <;> apply ofBool_congr <;> rcases hw with rfl | rfl <;>
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_setWidth, decide_eq_true_eq, Bool.or_eq_true, ne_eq] <;> omega
theorem sub_flags {x y : BitVec w} {c : BitVec 1} {bw v : W} (hw : w = 32 ∨ w = 64) (hc : bw.toNat % 2 + c.toNat = 1) (hv : v.setWidth w = x + ~~~y + c.setWidth w) :
    (v.extractLsb' (w - 1) 1).setWidth 64 = ((AddWithCarry x (~~~y) c).2.extractLsb' 3 1).setWidth 64 ∧
    Op.eval .eqz (tr w v) 0 0 = ((AddWithCarry x (~~~y) c).2.extractLsb' 2 1).setWidth 64 ∧
    W.ofBool (Op.eval (.borrow w) (x.setWidth 64) (y.setWidth 64) bw = 0#64) = ((AddWithCarry x (~~~y) c).2.extractLsb' 1 1).setWidth 64 ∧
    Op.eval (.ovfSub w) (x.setWidth 64) (y.setWidth 64) bw = ((AddWithCarry x (~~~y) c).2.extractLsb' 0 1).setWidth 64 := by
  obtain ⟨a, b, d, e⟩ := awc_flags x (~~~y) c (by omega)
  simp only [a, b, d, e, bit_wide, nz_flags hw hv, true_and]
  have := x.isLt; have := y.isLt; have := c.isLt
  have z (b : Bool) : (W.ofBool b = 0#64) = (b = false) := by cases b <;> simp [W.ofBool]
  simp only [Op.eval, sval_wide _ (show w ≤ 64 by omega), z]
  constructor <;> apply ofBool_congr <;> rcases hw with rfl | rfl <;>
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_true, ne_eq] <;> omega

theorem wide_narrow (x : BitVec w) (h : w ≤ 64) : (x.setWidth 64).setWidth w = x := by simp [h]
theorem tr_wide (x : BitVec w) (h : w ≤ 64) : tr w (x.setWidth 64) = x.setWidth 64 := by rw [tr, wide_narrow _ h]
theorem narrow_add (x y : W) (h : w ≤ 64) : (x + y).setWidth w = x.setWidth w + y.setWidth w := BitVec.setWidth_add _ _ h
theorem narrow_sub (x y : W) (h : w ≤ 64) : (x - y).setWidth w = x.setWidth w - y.setWidth w := by
  rw [BitVec.eq_sub_iff_add_eq, ← narrow_add _ _ h, BitVec.sub_add_cancel]
theorem sub_eq_add (x y : BitVec w) : x - y = x + ~~~y + 1#w := by rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
theorem one_wide (h : 0 < w) : (1#1).setWidth w = 1#w := by apply BitVec.eq_of_toNat_eq; simp

theorem add_val {x y : BitVec w} (hw : w = 32 ∨ w = 64) : (x.setWidth 64 + y.setWidth 64).setWidth w = x + y + (0#1).setWidth w := by
  have : w ≤ 64 := by omega
  simp [narrow_add, this]
theorem sub_val {x y : BitVec w} (hw : w = 32 ∨ w = 64) : (x.setWidth 64 - y.setWidth 64).setWidth w = x + ~~~y + (1#1).setWidth w := by
  have : w ≤ 64 := by omega
  rw [narrow_sub _ _ this, wide_narrow _ this, wide_narrow _ this, sub_eq_add, one_wide (by omega)]
theorem awc_val {x y : BitVec w} {v : W} (hw : w = 32 ∨ w = 64) (h : v.setWidth w = x + y + c.setWidth w) : tr w v = (AddWithCarry x y c).1.setWidth 64 := by
  rw [awc_fst _ _ _ (by omega), tr, h]
syntax "ours_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ours_simp $[$l:location]?) => `(tactic| ours_simp [eq_self] $[$l]?)
  | `(tactic| ours_simp [$ls,*] $[$l:location]?) => `(tactic| simp (disch := omega) only [ours, List.map, List.map_append, List.cons_append, List.nil_append, List.append_nil,
      A64.addFlags, A64.subFlags, nz, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, $ls,*] $[$l]?)

/-- The four flags and a register. -/
theorem Regs.flagsX {p : ProcState} {d : Nat} {n z c v x y : W} (R : Regs reg σ) (hd : d < 32) (h : n = p.N.setWidth 64 ∧ z = p.Z.setWidth 64 ∧ c = p.C.setWidth 64 ∧ v = p.V.setWidth 64)
    (e : p.DIT = (get σ PSTATE).DIT) (hx : x = y) :
    Regs (upd (upd (upd (upd (updX reg d x) nLoc n) zLoc z) cLoc c) vLoc v) (SailArm.setX (SailArm.set σ PSTATE p) d y) := by
  rw [flags_updX]; exact (R.flags h.1 h.2.1 h.2.2.1 h.2.2.2 e).setX hd hx

set_option hygiene false in
/-- The end of add, adds, sub, subs into a general register -/
macro "sum_done " d:term : tactic => `(tactic| with_reducible_and_instances first
  | exact hr.setX $d (awc_val hw (add_val hw)) | exact hr.setX $d (awc_val hw (sub_val hw))
  | exact hr.flagsX $d (add_flags hw (by decide) (add_val hw)) rfl (awc_val hw (add_val hw))
  | exact hr.flagsX $d (sub_flags hw (by decide) (sub_val hw)) rfl (awc_val hw (sub_val hw)))

/-! ## Shifted registers -/

def shOf : ShiftType → A64.Shift
  | .ShiftType_LSL => .lsl | .ShiftType_LSR => .lsr | .ShiftType_ASR => .asr | .ShiftType_ROR => .ror
def shv (ty : ShiftType) (x : BitVec w) (k : Nat) : BitVec w := match ty with
  | .ShiftType_LSL => x <<< k | .ShiftType_LSR => x >>> k | .ShiftType_ASR => x.sshiftRight k | .ShiftType_ROR => x.rotateRight k
def shTy (x : BitVec 2) : ShiftType := if x = 0 then .ShiftType_LSL else if x = 1 then .ShiftType_LSR else if x = 2 then .ShiftType_ASR else .ShiftType_ROR
theorem shiftOf_eq : ∀ x, shiftOf x = shOf (shTy x) := by decide
@[sail_spec] theorem decodeShift_spec : DecodeShift x σ = .ok (shTy x) σ := WP.eq (by
  rcases bv2 x with rfl | rfl | rfl | rfl <;> sail_run <;> sail_rfl)
@[sail_spec] theorem shiftReg_spec {ty : ShiftType} {m k : Nat} (h : Total σ) (hm : m < 32) (hw : w = 32 ∨ w = 64) : ShiftReg m ty k w σ = .ok (shv ty ((X σ m).setWidth w) k) σ := WP.eq (by
  cases ty <;> sail_run <;> sail_rfl)
theorem eval_shifted {ty : ShiftType} {x : BitVec w} (hw : w = 32 ∨ w = 64) (hk : k < w) (h : a.eval sym nx reg ld = x.setWidth 64) :
    (shifted w (shOf ty) a k).eval sym nx reg ld = (shv ty x k).setWidth 64 := by
  unfold shifted; split
  · rename_i e; rw [h, eq_of_beq e]; cases ty <;> simp [shv, BitVec.rotateRight, BitVec.rotateRightAux]
  have l : w ≤ 64 := by omega
  cases ty <;> simp (disch := omega) only [shOf, shv, ours, h, tr, Op.eval, wide_narrow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt, Nat.min_eq_left] <;>
    ext i hi <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight,
      BitVec.getLsbD_signExtend, BitVec.getLsbD_or, BitVec.getLsbD_rotateRight, BitVec.msb_signExtend, Nat.mod_eq_of_lt hk] <;>
    rcases hw with rfl | rfl <;> grind

end SailArm
