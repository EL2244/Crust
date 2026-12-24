import SailX86.ArShift
/-! # From the theorems on forms to the rows of the decoder -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem Executes.mono (x : Executes bs fs i) (h : ∀ f ∈ fs, f ∈ gs) : Executes bs gs i :=
  fun s μ sym a b T σ P F A => x s μ sym a b T σ P (fun f hf => F f (h f hf)) A
def _root_.Isa.X86.Dec.HRow.Sound (r : HRow) : Prop := ∀ bs h, hd bs = some h → r.is bs h = true → bs.length = r.len bs h → Executes bs (needs bs (r.ins bs h)) (r.ins bs h) ∧ strip (r.ins bs h) = r.ins bs h
def _root_.Isa.X86.Dec.VRow.Sound (r : VRow) : Prop := ∀ bs h, vhd bs = some h → r.is bs h = true → bs.length = r.len bs h → Executes bs (needs bs (r.ins bs h)) (r.ins bs h) ∧ strip (r.ins bs h) = r.ins bs h
def _root_.Isa.X86.Dec.ERow.Sound (r : ERow) : Prop := ∀ bs h, ehd bs = some h → r.is bs h = true → bs.length = r.len bs h → Executes bs (needs bs (r.ins bs h)) (r.ins bs h) ∧ strip (r.ins bs h) = r.ins bs h

theorem rmo_isReg : (rmo x b bs k N).isReg = ((bs.getD k 0#8).extractLsb' 6 2 == 3#2) := by
  by_cases c : (bs.getD k 0#8).extractLsb' 6 2 = 3#2
  · simp only [rmo, c, if_true, beq_self_eq_true]
  · rw [beq_false_of_ne c]; simp only [rmo, c, if_false]; repeat' split
    all_goals rfl
theorem rmo_fin (h : (bs.getD k 0#8).extractLsb' 6 2 = 3#2) : (rmo x b bs k N).fin = k + 1 := by simp only [rmo, h, if_true]
theorem ehd_head (H : ehd bs = some h) : bs.head? = some 0x62#8 := by
  simp only [ehd] at H; split at H <;> cases H
  rename_i a; cases bs <;> simp at a ⊢; exact a.1
theorem vhd_head (H : vhd bs = some h) : bs.head? ≠ some 0x62#8 := by
  simp only [vhd] at H; repeat' split at H
  all_goals cases H
  all_goals rename_i a; cases bs <;> simp at a ⊢; simp [a.1]

/-! Sail's tables of valid encodings allow what a row allows -/

def bools : List Bool := [false, true]
theorem mem_bools (b) : b ∈ bools := by cases b <;> decide
def vAgrees (fs : List Need) (r : VRow) : Bool :=
  let t := vexForms r.map r.op (get_mandatory_prefix (VH.pfx ⟨0, 0, 0, false, false, 0, r.pp, r.map, r.op, 0⟩))
  (r.map == 1 || r.map == 2 || r.map == 3) && (!kReg r.map r.op.toNat || r.k) && (r.modrm || r.map == 1 && r.op == 0x77#8) &&
  (List.range 8).all (fun d => !r.digit.all (BitVec.ofNat 3 d == ·) || vex_digit_valid r.map r.op d) &&
  bools.all fun l => !r.l.all (l == ·) || (bools.all fun w => bools.all fun v => bools.all fun g => !(r.w.all (w == ·) && r.reg.all (g == ·) && (r.v || !v)) ||
      t.getLsbD ((if l then 8 else 0) + (if w then 4 else 0) + (if v then 2 else 0) + (if !(r.map == 1 && r.op == 0x77#8) && !g then 1 else 0))) &&
    (if vex_opmask_insn r.map r.op.toNat then fs.contains .avx512
     else if r.map = 2 then r.op.toNat != 19 && (r.op.toNat < 80 || (83 < r.op.toNat && r.op.toNat < 144) || 223 < r.op.toNat || (fmaOp r.op.toNat && fs.contains .fma) || (219 < r.op.toNat && fs.contains (if l then .vaes else .aesni)))
     else r.map != 3 || (r.op.toNat != 29 && r.op.toNat != 68 && (r.op.toNat != 206 || fs.contains .gfni) && r.op.toNat != 207 && r.op.toNat != 223))
theorem vex_ok {r : VRow} (fs) (a : vAgrees fs r = true) (ok : r.is bs h = true) : vexOk fs h.map h.op h.pfx (bs.getD h.k 0#8) = true := by
  obtain ⟨r', x, b, w, l, v, pp, map, op, k⟩ := h
  simp only [VRow.is, VH.rm, rmo_isReg, regF, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o1⟩, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := ok
  simp only [vAgrees, Bool.and_eq_true, List.all_eq_true] at a
  obtain ⟨⟨⟨⟨a1, a2⟩, -⟩, a3⟩, a4⟩ := a
  generalize bs.getD k 0#8 = mr at *
  have b3 := a3 (mr.extractLsb' 3 3).toNat (List.mem_range.2 (BitVec.isLt _))
  have b4 := a4 l (mem_bools _)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, o4] at b3
  rw [o2] at b4
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at b3 b4
  have b5 := b4.1 w (mem_bools _) (v != 0) (mem_bools _) (mr.extractLsb' 6 2 == 3#2) (mem_bools _)
  rw [o1, o3, show (r.v || !(v != 0)) = true by simpa using o5] at b5
  simp only [vexOk, Bool.and_eq_true]
  exact ⟨⟨⟨⟨a1, b5⟩, b3⟩, by cases c : kReg r.map r.op.toNat <;> simp_all⟩, b4.2⟩
def eAgrees (fs : List Need) (r : ERow) : Bool :=
  (r.map == 1 || r.map == 2 || r.map == 3) && fs.contains .avx512 && (!evex_kreg_destination r.map r.op r.pp || r.k) && (!evex_gpr_destination r.map r.op r.pp || r.g || r.k) &&
  bools.all fun w => bools.all fun g => (List.range 8).all fun d => !(r.w.all (w == ·) && r.reg.all (g == ·) && r.digit.all (BitVec.ofNat 3 d == ·)) ||
    extOk fs (evex_extension r.map r.op r.pp (bool_to_bit w) (BitVec.ofNat 3 d)) &&
    ((if r.map = 1 then evex_form_0f else if r.map = 2 then evex_form_0f38 else evex_form_0f3a) r.op r.pp (bool_to_bit w) (BitVec.ofNat 3 d) g).any fun f =>
      (!r.bc || g || f.bcst != 0) && r.ll.all (fun l => l < 3 && (f.lengths == 0#3 || f.lengths.extractLsb' l 1 == 1#1)) &&
      (match f.vvvv with | .V_REG => true | .V_NONE => !r.v | .V_VSIB => false) &&
      (r.mask == .none || match f.masking with | .K_NONE | .K_NONE_RM | .K_NONE_K => false | _ => true) &&
      (!(r.mask == .zero || r.mask == .zeroReg && g) || match f.masking with | .K_ZERO => true | .K_ZERO_RM => g | _ => false)
theorem evex_ok {r : ERow} (fs) (a : eAgrees fs r = true) (ok : r.is bs h = true) : evexOk fs h (bs.getD 5 0#8) = true := by
  obtain ⟨r', x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [ERow.is, EH.rm, rmo_isReg, regF, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o1⟩, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩, -⟩ := ok
  simp only [eAgrees, Bool.and_eq_true, List.all_eq_true] at a
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := a
  generalize bs.getD 5 0#8 = mr at *
  have b := a5 w (mem_bools _) (mr.extractLsb' 6 2 == 3#2) (mem_bools _) (mr.extractLsb' 3 3).toNat (List.mem_range.2 (BitVec.isLt _))
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, o1, o3, o4] at b
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at b
  obtain ⟨b0, f, hf, ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := b
  simp only [evexOk, Bool.and_eq_true, Option.any_eq_true]
  have l := b2 ll (List.contains_iff_mem.1 o2)
  refine ⟨⟨a1, a2⟩, f, hf, ⟨⟨⟨⟨⟨⟨?_, l⟩, b0⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> clear hf <;> generalize (mr.extractLsb' 6 2 == 3#2) = g at *
  · cases bc <;> cases g <;> simp_all
  · split <;> simp_all
  · generalize r.mask = k at *; generalize f.masking = q at *; cases c : aaa == 0 <;> cases k <;> cases q <;> simp_all
  · generalize r.mask = k at *; generalize f.masking = q at *; cases c : z == 0#1 <;> cases k <;> cases q <;> simp_all
  · cases c : evex_kreg_destination r.map r.op r.pp <;> simp_all
  · cases c : evex_gpr_destination r.map r.op r.pp <;> cases e : r.g <;> simp_all

/-- One goal for each row of a list -/
macro "rows" " [" l:ident "]" : tactic => `(tactic| (simp only [$l:ident, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; repeat' apply And.intro))
set_option hygiene false in
macro "needs_ok" : tactic => `(tactic| first | exact List.forall_mem_nil _ | ((repeat' split) <;> simp [needs, vI, sI, vexOps, evexOps, vexShOps, evexShOps, xMn, *]))
set_option hygiene false in
macro "row_facts" : tactic => `(tactic| simp only [VRow.is, VRow.len, ERow.is, ERow.len, Option.all_some, Option.all_none, Bool.and_eq_true, beq_iff_eq, Bool.true_or, Bool.false_or, Bool.or_true,
  Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, and_true, true_and, if_true, if_false, Bool.false_eq_true, BitVec.ofNat_eq_ofNat, Nat.add_zero, List.contains_eq_mem, List.mem_cons,
  List.not_mem_nil, or_false, decide_eq_true_eq, bne_self_eq_false, Bool.or_false, Bool.false_and, Bool.and_false, reduceCtorEq, Bool.not_eq_true', beq_false_of_ne, ne_eq, not_false_eq_true] at ok hl)
set_option hygiene false in
/-- the row from the theorem t, which asks for the features fs -/
macro "hrow " t:term:max fs:term:max : tactic => `(tactic| (
  intro bs h H ok hl
  dsimp only at ok hl ⊢
  refine ⟨Executes.mono (fs := $fs) ?_ (by needs_ok), rfl⟩
  first | exact $t bs h H (by simp only [Bool.and_eq_true, beq_iff_eq] at ok ⊢; simp only [ok, hl, and_self]) | skip))
set_option hygiene false in
macro "vrow " t:term:max fs:term:max : tactic => `(tactic| (
  intro bs h H ok hl
  have v := vex_ok $fs (by decide +kernel) ok
  have hh := vhd_head H
  row_facts
  refine ⟨Executes.mono (fs := $fs) ($t bs h H ?_) (by needs_ok), rfl⟩
  simp only [vexOkBin, vexOkSh, Bool.and_eq_true, v, and_true]
  simp only [VH.rm, rmo_isReg, beq_iff_eq] at ok hl ⊢
  try rw [rmo_fin (by simp only [ok])] at hl
  try rw [rmo_fin (by simp only [ok])]
  simp [ok, hl, -List.getD_eq_getElem?_getD]))
set_option hygiene false in
macro "erow " t:term:max fs:term:max : tactic => `(tactic| (
  intro bs h H ok hl
  have v := evex_ok $fs (by decide +kernel) ok
  have hh := ehd_head H
  row_facts
  refine ⟨Executes.mono (fs := $fs) ($t bs h H ?_) (by needs_ok), rfl⟩
  simp only [evexOkBin, evexOkSh, Bool.and_eq_true, v, and_true]
  simp only [EH.rm, rmo_isReg, beq_iff_eq] at ok hl ⊢
  try rw [rmo_fin (by simp only [ok])] at hl
  try rw [rmo_fin (by simp only [ok])]
  simp_all [-List.getD_eq_getElem?_getD]))

end SailX86
