import SailX86.Rows
import SailX86.FloatVal
import Isa.X86.Decode.Doubles
/-! # The rows of Decode/Doubles -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec Fp

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem nearest_spec (t : Total σ) (m : get σ __mxcsr = 0x1fbf#32) (h : ∀ a ∈ l, F64.plain a = true) : X86Ext.nearest name l r σ = .ok (Float.Model.UnpackedFloat.pack .binary64 r) σ := WP.eq (by
  have : l.all (X86Ext.double · |>.isFinite) = true := List.all_eq_true.2 fun a x => finite_of (h a x)
  sail_run [X86Ext.nearest, m, this]; sail_rfl)
set_option hygiene false in
macro "one_double " e:term:max f:term:max : tactic => `(tactic| (
  have e : $f σ = .ok _ σ := nearest_spec t m (by simp [p])
  rw [$e h] at e
  exact WP.eq (by sail_run using [e]; sail_rfl)))
attribute [local irreducible] F64.fma F64.fmaOk
def asFma : PackedBinOp → W → W → Bool × W × W × W
  | .PB_FAdd, x, y => (false, x, 0x3ff0000000000000, y)
  | .PB_FSub, x, y => (true, x, 0x3ff0000000000000, y)
  | _, x, y => (false, x, y, 0x8000000000000000)
theorem two_spec (t : Total σ) (m : get σ __mxcsr = 0x1fbf#32) (op) (o : op = .PB_FAdd ∨ op = .PB_FSub ∨ op = .PB_FMul) (x y : W) : let q := asFma op x y
    F64.fmaOk false q.1 q.2.1 q.2.2.1 q.2.2.2 = true → packed_elem_op op x y σ = .ok (F64.fma false q.1 q.2.1 q.2.2.1 q.2.2.2) σ := by
  rcases o with rfl | rfl | rfl <;> intro q h <;> have p := (fma_finite h).1 <;> dsimp only [q, asFma] at h p ⊢
  · one_double Fp.add_eq (X86Ext.__f64_add x y)
  · one_double Fp.sub_eq (X86Ext.__f64_sub x y)
  · one_double Fp.mul_eq (X86Ext.__f64_mul x y)
def ternary (np nc : Bool) : PackedTernaryOp := if np then (if nc then .PT_FNMSub else .PT_FNMAdd) else if nc then .PT_FMSub else .PT_FMAdd
theorem three_spec (t : Total σ) (m : get σ __mxcsr = 0x1fbf#32) (np nc) (x y z : W) (h : F64.fmaOk np nc x y z = true) : packed_ternary_elem (ternary np nc) x y z σ = .ok (F64.fma np nc x y z) σ := by
  have p := (fma_finite h).1
  cases np <;> cases nc <;> dsimp only [ternary]
  · one_double Fp.fmadd_eq (X86Ext.__f64_fmadd x y z)
  · one_double Fp.fmsub_eq (X86Ext.__f64_fmsub x y z)
  · one_double Fp.fnmadd_eq (X86Ext.__f64_fnmadd x y z)
  · one_double Fp.fnmsub_eq (X86Ext.__f64_fnmsub x y z)
theorem binop_at (op) {k n : Nat} {a b : BitVec n} (g : Nat → BitVec k) (k0 : 0 < k) (h : ∀ j < n / k, packed_elem_op op (a.extractLsb' (j * k) k) (b.extractLsb' (j * k) k) σ = .ok (g j) σ) :
    packed_binop op k a b σ = .ok (lanes n k g) σ := by
  refine WP.eq ?_
  sail_run
  refine WP.lanes (k := k) _ (count_nat _) (fun r j hj => ?_) (by sail_run; exact ⟨rfl, rfl⟩)
  sail_run using [h j hj]
  exact ⟨congrArg _ (update_elem r k0 _ rfl rfl), rfl⟩
theorem ternop_at (op) {k n : Nat} {a b c : BitVec n} (g : Nat → BitVec k) (k0 : 0 < k) (h : ∀ j < n / k, packed_ternary_elem op (a.extractLsb' (j * k) k) (b.extractLsb' (j * k) k) (c.extractLsb' (j * k) k) σ = .ok (g j) σ) :
    packed_ternop op k a b c σ = .ok (lanes n k g) σ := by
  refine WP.eq ?_
  sail_run
  refine WP.lanes (k := k) _ (count_nat _) (fun r j hj => ?_) (by sail_run; exact ⟨rfl, rfl⟩)
  sail_run using [h j hj]
  exact ⟨congrArg _ (update_elem r k0 _ rfl rfl), rfl⟩
theorem two_lanes (op) (o : op = .PB_FAdd ∨ op = .PB_FSub ∨ op = .PB_FMul) (n : Nat) (a b : BitVec n) (σ) (t : Total σ) (m : get σ __mxcsr = 0x1fbf#32)
    (h : ∀ j < n / 64, let q := asFma op (a.extractLsb' (j * 64) 64) (b.extractLsb' (j * 64) 64); F64.fmaOk false q.1 q.2.1 q.2.2.1 q.2.2.2 = true) :
    packed_binop op 64 a b σ = .ok (lanes n 64 fun j => let q := asFma op (a.extractLsb' (j * 64) 64) (b.extractLsb' (j * 64) 64); F64.fma false q.1 q.2.1 q.2.2.1 q.2.2.2) σ :=
  binop_at op _ (by omega) fun j hj => two_spec t m op o _ _ (h j hj)
theorem three_lanes (np nc op) (o : op = ternary np nc) (n : Nat) (a b c : BitVec n) (σ) (t : Total σ) (m : get σ __mxcsr = 0x1fbf#32)
    (h : ∀ j < n / 64, F64.fmaOk np nc (a.extractLsb' (j * 64) 64) (b.extractLsb' (j * 64) 64) (c.extractLsb' (j * 64) 64) = true) :
    packed_ternop op 64 a b c σ = .ok (lanes n 64 fun j => F64.fma np nc (a.extractLsb' (j * 64) 64) (b.extractLsb' (j * 64) 64) (c.extractLsb' (j * 64) 64)) σ :=
  ternop_at op _ (by omega) fun j hj => o ▸ three_spec t m np nc _ _ _ (h j hj)

/-- What fp requires: the value of MXCSR, and plain numbers in every lane -/
theorem required {f : Nat → E} (R : Regs reg σ) (c : Cfg σ) (n : Nat) (h : ∀ r ∈ Vec.eq ((E.reg Loc.mxcsr).ext 0 16) (.c 0x1fbf) :: (Vec.setLanes d n (Vec.pack 64 f)).filterMap (Vec.plain ·.2), r.eval sym nx reg ld ≠ 0) :
    get σ __mxcsr = 0x1fbf#32 ∧ ∀ j < n, j < 8 → ∀ np nc x y z, f j = .op (.fma np nc) x y z → F64.fmaOk np nc (x.eval sym nx reg ld) (y.eval sym nx reg ld) (z.eval sym nx reg ld) = true := by
  refine ⟨?_, fun j hj h8 np nc x y z e => ?_⟩
  · have a := h _ (.head _); have b := congrArg BitVec.toNat c.mx
    simp only [Vec.eq, ours, R.mxcsr, Op.eval, W.ofBool] at a
    have a : (((get σ __mxcsr).setWidth 64).extractLsb' 0 16).setWidth 64 ^^^ (0x1fbf : W) = 0#64 := by simpa using a
    have a := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 a); have := (get σ __mxcsr).isLt
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow] at *; omega
  · have a := h (.op (.fmaOk np nc) x y z) (.tail _ (List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 h8, rfl⟩, by simp only [hj, if_true, Vec.pack, e, Vec.plain]⟩))
    simpa [ours, Op.eval, W.ofBool] using a
def vexOkFma (op : Byte) (bs : List Byte) (h : VH) : Bool :=
  h.map == 2 && h.pp == 1#2 && h.op == op && h.w == true && bs.length == (h.rm bs).fin && vexOk [.fma] h.map h.op h.pfx (bs.getD h.k 0#8)
theorem lane_el : Vec.lane o 64 l = Vec.el o 64 l := rfl
set_option hygiene false in
macro "double_elems" : tactic => `(tactic| (
  simp only [asFma, Vec.fadd, Vec.fsub, Vec.fmul, Vec.one, Vec.negZero, Vec.fmaOrd, Nat.reduceEqDiff, if_true, if_false, lane_el, eval_op, Op.eval, eval_c, slice_zero]
  elems [hr]))
set_option hygiene false in
macro "doubles " u:term : tactic => `(tactic| (
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [vexOkBin, vexOkFma, Bool.and_eq_true, beq_iff_eq] at ok
  first | obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok | obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [vexOps, VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases <;> cases vl
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.fp, Vec.fmaP] at h1
    subst h1
    obtain ⟨mx, rq⟩ := required hr hc _ fi.2
    ours_simp at rq
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [vex_elem] using [$u]
    all_goals first
      | (post_plain; plain_write; rw [slice_lanes hj]; double_elems; try with_reducible rfl)
      | sail_inv
      | simp only [sail_simp, mx]; done
      | (intro j hj; have := rq j hj (by omega) _ _ _ _ _ rfl; revert this; double_elems; try with_reducible exact id)))
theorem dAdd (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x58#8 bs h = true) : Executes bs [] (vI .vaddpd (vexOps bs h)) := by
  doubles (two_lanes .PB_FAdd (by simp))
theorem dMul (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x59#8 bs h = true) : Executes bs [] (vI .vmulpd (vexOps bs h)) := by
  doubles (two_lanes .PB_FMul (by simp))
theorem dSub (bs h) (H : vhd bs = some h) (ok : vexOkBin 1 0x5c#8 bs h = true) : Executes bs [] (vI .vsubpd (vexOps bs h)) := by
  doubles (two_lanes .PB_FSub (by simp))
theorem dFmadd132 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0x98#8 bs h = true) : Executes bs [.fma] (vI .vfmadd132pd (vexOps bs h)) := by
  doubles (three_lanes false false .PT_FMAdd rfl)
theorem dFmsub132 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0x9a#8 bs h = true) : Executes bs [.fma] (vI .vfmsub132pd (vexOps bs h)) := by
  doubles (three_lanes false true .PT_FMSub rfl)
theorem dFnmadd132 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0x9c#8 bs h = true) : Executes bs [.fma] (vI .vfnmadd132pd (vexOps bs h)) := by
  doubles (three_lanes true false .PT_FNMAdd rfl)
theorem dFnmsub132 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0x9e#8 bs h = true) : Executes bs [.fma] (vI .vfnmsub132pd (vexOps bs h)) := by
  doubles (three_lanes true true .PT_FNMSub rfl)
theorem dFmadd213 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0xa8#8 bs h = true) : Executes bs [.fma] (vI .vfmadd213pd (vexOps bs h)) := by
  doubles (three_lanes false false .PT_FMAdd rfl)
theorem dFmsub213 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0xaa#8 bs h = true) : Executes bs [.fma] (vI .vfmsub213pd (vexOps bs h)) := by
  doubles (three_lanes false true .PT_FMSub rfl)
theorem dFnmadd213 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0xac#8 bs h = true) : Executes bs [.fma] (vI .vfnmadd213pd (vexOps bs h)) := by
  doubles (three_lanes true false .PT_FNMAdd rfl)
theorem dFnmsub213 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0xae#8 bs h = true) : Executes bs [.fma] (vI .vfnmsub213pd (vexOps bs h)) := by
  doubles (three_lanes true true .PT_FNMSub rfl)
theorem dFmadd231 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0xb8#8 bs h = true) : Executes bs [.fma] (vI .vfmadd231pd (vexOps bs h)) := by
  doubles (three_lanes false false .PT_FMAdd rfl)
theorem dFmsub231 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0xba#8 bs h = true) : Executes bs [.fma] (vI .vfmsub231pd (vexOps bs h)) := by
  doubles (three_lanes false true .PT_FMSub rfl)
theorem dFnmadd231 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0xbc#8 bs h = true) : Executes bs [.fma] (vI .vfnmadd231pd (vexOps bs h)) := by
  doubles (three_lanes true false .PT_FNMAdd rfl)
theorem dFnmsub231 (bs h) (H : vhd bs = some h) (ok : vexOkFma 0xbe#8 bs h = true) : Executes bs [.fma] (vI .vfnmsub231pd (vexOps bs h)) := by
  doubles (three_lanes true true .PT_FNMSub rfl)

set_option hygiene false in
macro "frow " t:term:max : tactic => `(tactic| (
  intro bs h H ok hl
  have v := vex_ok [.fma] (by decide +kernel) ok
  row_facts
  refine ⟨Executes.mono ($t bs h H ?_) (by simp [needs, vI]), rfl⟩
  simp only [vexOkFma, Bool.and_eq_true, v, and_true]
  simp [ok, hl, -List.getD_eq_getElem?_getD]))
theorem vexDoubles_ok : ∀ r ∈ vexDoubles, r.Sound := by
  rows [vexDoubles]
  · vrow dAdd []
  · vrow dMul []
  · vrow dSub []
  · frow dFmadd132
  · frow dFmsub132
  · frow dFnmadd132
  · frow dFnmsub132
  · frow dFmadd213
  · frow dFmsub213
  · frow dFnmadd213
  · frow dFnmsub213
  · frow dFmadd231
  · frow dFmsub231
  · frow dFnmadd231
  · frow dFnmsub231

end SailX86
