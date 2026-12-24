import SailX86.Vec
/-! # Bits of Sail's branchless helpers; flags; mask registers -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
def zb (x : BitVec n) : BitVec 1 := if x = 0#n then 1#1 else 0#1
theorem b_step {x y : BitVec 512} {k : Nat} (h : ∀ i, y.getLsbD i = true ↔ ∃ j < k, x.getLsbD (i + j) = true) (i) : (y ||| y >>> k).getLsbD i = true ↔ ∃ j < 2 * k, x.getLsbD (i + j) = true := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, Bool.or_eq_true, h]
  constructor
  · rintro (⟨j, a, b⟩ | ⟨j, a, b⟩)
    · exact ⟨j, by omega, b⟩
    · exact ⟨k + j, by omega, by rwa [show i + (k + j) = k + i + j by omega]⟩
  · rintro ⟨j, a, b⟩
    by_cases c : j < k
    · exact .inl ⟨j, c, b⟩
    · exact .inr ⟨j - k, by omega, by rwa [show k + i + (j - k) = i + j by omega]⟩
theorem b_one {x : BitVec 1} {p : Prop} [Decidable p] (h : x.getLsbD 0 = true ↔ p) : x = if p then 1#1 else 0#1 := by
  rcases bv1 x with rfl | rfl <;> simp at h <;> simp [h]
@[sail_simp] theorem b_nonzero (x : BitVec n) (h : n ≤ 512) : is_nonzero x = ~~~zb x := by
  have := b_step (b_step (b_step (b_step (b_step (b_step (b_step (b_step (b_step (x := x.setWidth 512) (y := x.setWidth 512) (k := 1) (by simp))))))))) 0
  have a (y : BitVec 512) : (BitVec.access (BitVec.access y 0) 0).getLsbD 0 = y.getLsbD 0 := by simp [access_eq]
  have e : (is_nonzero x).getLsbD 0 = true ↔ ¬ x = 0#n := by
    refine ((iff_of_eq (congrArg (· = true) (a _))).trans this).trans ⟨fun ⟨j, _, c⟩ z => by simp [z] at c, fun z => Classical.byContradiction fun c => z ?_⟩
    ext i hi; have := fun a => c ⟨i, by omega, a⟩
    simpa [show i < 512 by omega, hi] using this
  rw [b_one e, zb]; by_cases z : x = 0#n <;> simp [z]
@[sail_simp] theorem b_zero (x : BitVec n) (h : n ≤ 512) : is_zero x = zb x := by rw [is_zero, b_nonzero x h]; exact BitVec.not_not
theorem b_eqz (x : W) : Op.eval .eqz x b c = (zb x).setWidth 64 := by unfold zb; by_cases h : x = 0#64 <;> simp [Op.eval, W.ofBool, h]
theorem zb_wide (x : BitVec n) (h : n ≤ m) : zb (x.setWidth m) = zb x := by
  unfold zb; congr 1; apply propext; constructor <;> intro e
  · have := congrArg (·.setWidth n) e; simpa [h] using this
  · simp [e]
@[sail_simp] theorem blend_one (a b : BitVec n) : blend a b 1#1 = b := by
  ext i hi; simp [blend, sign_extend, Sail.BitVec.signExtend, compl_eq, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, Sail.BitVec.length, hi]
@[sail_simp] theorem blend_zero (a b : BitVec n) : blend a b 0#1 = a := by
  ext i hi; simp [blend, sign_extend, Sail.BitVec.signExtend, compl_eq, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, Sail.BitVec.length, hi]
theorem b_zf (r : BitVec n) (h : n = 32 ∨ n = 64) : (BitVec.subInt ((0#1 ++ r).setWidth (n + 1)) 1).extractLsb' n 1 = zb r := by
  have := r.isLt
  have a : (0#1 ++ r).toNat = r.toNat := by rw [BitVec.toNat_append]; simp
  have z : r = 0#n ↔ r.toNat = 0 := ⟨fun e => by simp [e], fun e => BitVec.eq_of_toNat_eq (by simpa using e)⟩
  apply BitVec.eq_of_toNat_eq
  rcases h with rfl | rfl <;> simp only [zb, z, BitVec.subInt, BitVec.extractLsb'_toNat, BitVec.toNat_sub, BitVec.toNat_setWidth, a, Nat.shiftRight_eq_div_pow] <;> split <;> simp <;> omega
@[sail_spec] theorem b_szp {r : BitVec n} (h : n = 32 ∨ n = 64) : update_SF_ZF_PF r σ = .ok () (set (set (set σ SF (r.extractLsb' (n - 1) 1)) ZF (zb r)) PF (compute_PF (Sail.BitVec.extractLsb r 7 0))) := by
  rw [← b_zf r h]; unfold update_SF_ZF_PF
  simp only [access_eq, Sail.BitVec.length, show ((n : Int) - 1).toNat = n - 1 by omega]; unfold set; rfl
@[ours] theorem seen_cf : seen τ Loc.cf = (get τ CF).setWidth 64 := rfl
@[ours] theorem seen_zf : seen τ Loc.zf = (get τ ZF).setWidth 64 := rfl
@[ours] theorem seen_sf : seen τ Loc.sf = (get τ SF).setWidth 64 := rfl
@[ours] theorem seen_of : seen τ Loc.of = (get τ OF).setWidth 64 := rfl
@[sail_spec] theorem b_wk {v : W} (h : Total σ) : write_kreg n v σ = .ok () (setK σ n v) := WP.eq (by sail_run; simp [setK, vectorUpdate])
theorem Regs.setK {d : Nat} {v v' : W} (R : Regs reg σ) (h : d < 8) (e : v = v') : Regs (upd reg (Loc.k d) v) (SailX86.setK σ d v') := by
  subst e; cases R
  constructor <;> (try simp only [getSetK, Z_setK, G_setK]) <;> intros <;> first | (rw [upd_ne (by loc_omega)]; solve_by_elim) | skip
  rename_i n hn
  rw [K_setK _ _ h hn]; split
  · subst d; rw [upd_same]
  · rw [upd_ne (by loc_omega)]; solve_by_elim
theorem b_sar (x : BitVec n) (k : Nat) (h : n = 32 ∨ n = 64) : zopz0zKzKzK x k = x.sshiftRight k := by
  have s : (x.extractLsb' (n - 1) 1).signExtend n = if x.msb then BitVec.allOnes n else 0#n := by
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb']
    cases m : x.getLsbD (n - 1) <;> by_cases e : i = 0 <;> simp [hi, e, m, -BitVec.getLsbD_eq_getElem] <;> omega
  have e : zopz0zKzKzK x k = (((x ^^^ (x.extractLsb' (n - 1) 1).signExtend n).setWidth (n + 64) >>> k).extractLsb' 0 n) ^^^ (x.extractLsb' (n - 1) 1).signExtend n := by
    rcases h with rfl | rfl <;> rfl
  rw [e, s]
  ext i hi
  have := BitVec.getLsbD_of_ge x (k + i)
  cases m : x.msb <;> by_cases a : k + i < n <;>
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_sshiftRight, m, hi, a, show ¬ n ≤ i by omega, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, Bool.false_eq_true, if_true, if_false, Nat.zero_add] <;> first | (simp [show k + i < n + 64 by omega]; done) | (rw [this (by omega)]; simp)
theorem nar_shl (x : BitVec 32) (k : Nat) : (x.setWidth 64 <<< k).setWidth 32 = x <<< k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show i < 64 by omega, show i - k < 64 by omega]
theorem nar_shr (x : BitVec 32) (k : Nat) : (x.setWidth 64 >>> k).setWidth 32 = x >>> k := by
  ext i hi; have := BitVec.getLsbD_of_ge x (k + i); by_cases a : k + i < 64 <;> simp [← BitVec.getLsbD_eq_getElem, hi, a]; exact this (by omega)
theorem nar_sar (x : BitVec 32) (k : Nat) (h : k < 32) : ((x.signExtend 64).sshiftRight k).setWidth 32 = x.sshiftRight k := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, hi, show ¬ 64 ≤ i by omega, show ¬ 32 ≤ i by omega,
    show k + i < 64 by omega]; simp
theorem sar_nat (x : W) (k : Nat) (h : k < 64) : Op.eval .sar x (BitVec.ofNat 64 k) c = x.sshiftRight k := by
  simp only [Op.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), show min k 63 = k by omega]
theorem slice32 (y : W) (k : Nat) (h : k < 32) : y.extractLsb' k 1 = (y.setWidth 32).extractLsb' k 1 := (slice_wide _ (by omega)).symm
theorem wn32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by simp
theorem xor_wide (a b : BitVec 1) : a.setWidth 64 ^^^ b.setWidth 64 = (a ^^^ b).setWidth 64 := by revert a b; decide
theorem upd_g {n d : Nat} {v v' : W} (R : Regs reg σ) (hn : n < 16) (e : v = v') : upd reg d v n = if d = n then v' else G σ n := by rw [upd_ite, R.g _ hn, e]
theorem upd_k {n d : Nat} {v v' : W} (R : Regs reg σ) (hn : n < 8) (_ : d < 8) (e : v = v') : upd reg (Loc.k d) v (Loc.k n) = if d = n then v' else K σ n := by
  split
  · subst d; rw [upd_same, e]
  · rw [upd_ne (by loc_omega), R.k _ hn]
set_option hygiene false in
/-- regs_fields, with the equation of the written register's value left -/
macro "regs_vals" : tactic => `(tactic| (
  refine ⟨fun n hn => ?_, ?_, ?_, ?_, ?_, ?_, fun n hn => ?_, fun n hn l hl => ?_⟩ <;>
  (try simp (disch := first | omega | exact reg4_lt _ _ | loc_omega) only [seen_cf, seen_zf, seen_sf, seen_of, upd_ne, upd_same, G_setG, K_setK, getSet, getSetG, getSetZ, getSetK, set_G, set_Z, set_K, G_setZ, G_setK, Z_setG, Z_setK, K_setG, K_setZ]) <;>
  first | (with_reducible first | exact hr.g _ hn | exact hr.cf | exact hr.zf | exact hr.sf | exact hr.of | exact hr.mxcsr | exact hr.k _ hn | exact hr.z _ hn _ hl | rfl) | (refine upd_g hr hn ?_) | (refine upd_k hr hn ‹_› ?_) | skip))
syntax "b_vals" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules | `(tactic| b_vals [$ls,*]) => `(tactic| first
  | (with_reducible rfl)
  | (simp (disch := omega) only [b_eqz, sar_nat, xor_wide, BitVec.setWidth_eq, BitVec.signExtend_eq, seval, $ls,*]; done)
  | (simp (disch := omega) only [b_eqz, sar_nat, xor_wide, slice_zero, slice32, wn32, nar_shl, nar_shr, nar_sar, zb_wide, seval, $ls,*]))
set_option hygiene false in
macro "leg_open" : tactic => `(tactic| (
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok))
theorem not16 (a b) : ¬ 16 ≤ reg4 a b := Nat.not_le.2 (reg4_lt ..)

end SailX86
