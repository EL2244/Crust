import SailArm.LanesMul
import SailArm.VdArith
import Isa.A64.Forms.Sat
/-! # sqdmulh, sqrdmulh: FPSR.QC may change, and our model leaves FPSR unspecified -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000
variable {T : Setup}

def satTo (k : Nat) (i : Int) : BitVec k := BitVec.ofInt k (if 2 ^ (k - 1) - 1 < i then 2 ^ (k - 1) - 1 else if i < -2 ^ (k - 1) then -2 ^ (k - 1) else i)
theorem satQ_spec {k : Nat} {Q : BitVec k × Bool → St → Prop} (hk : k = 16 ∨ k = 32) (q : ∀ b, Q (satTo k i, b) σ) : WP (SignedSatQ i k) σ Q F := by
  rcases hk with rfl | rfl <;> sail_run [subr15, subr31] <;> refine (congrArg (fun x => Q (x, _) σ) (?_ : satTo _ i = _)).mp (q _) <;> rw [subrange_low _ _ _ rfl] <;> unfold satTo <;> congr 1 <;> simp <;> (repeat' split) <;> first | rfl | omega
def halves (r : Bool) (x y : BitVec k) : BitVec k := satTo k ((2 * x.toInt * y.toInt + if r then 2 ^ (k - 1) else 0) / 2 ^ k)
theorem rshr_spec {k : Nat} (hk : k = 16 ∨ k = 32) : RShr i k r σ = .ok ((i + if r then 2 ^ (k - 1) else 0) / 2 ^ k) σ := WP.eq (by
  rcases hk with rfl | rfl <;> cases r <;> sail_run <;> simp)

theorem sat_range (B p q : Int) (hB : B = 2 ^ 15 ∨ B = 2 ^ 31) (a : -B ≤ p) (b : p < B) (c : -B ≤ q) (d : q < B) :
    -(B * B - B) ≤ p * q ∧ (p * q ≤ B * B - B ∨ (p = -B ∧ q = -B)) := by
  have n {u v : Int} (h : 0 ≤ u) (k : 0 ≤ v) : 0 ≤ u * v := Int.mul_nonneg h k
  have e1 := n (u := p + B) (v := q + B) (by omega) (by omega)
  have e2 := n (u := B - 1 - p) (v := B - 1 - q) (by omega) (by omega)
  have e3 := n (u := p + B) (v := B - 1 - q) (by omega) (by omega)
  have e4 := n (u := B - 1 - p) (v := q + B) (by omega) (by omega)
  have e5 (h : -B < p) := n (u := p + B - 1) (v := B - 1 - q) (by omega) (by omega)
  have e6 (h : -B < q) := n (u := B - 1 - p) (v := q + B - 1) (by omega) (by omega)
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at e1 e2 e3 e4 e5 e6
  rcases hB with rfl | rfl <;> omega
theorem sat_least (x : BitVec k) (hk : k = 16 ∨ k = 32) : (Op.eval .eqz (x.setWidth 64 ^^^ BitVec.ofNat 64 (2 ^ (k - 1))) 0 0 = 0) = ¬ x.toInt = -2 ^ (k - 1) := by
  have : (x.setWidth 64 ^^^ BitVec.ofNat 64 (2 ^ (k - 1)) = 0#64) = (x.toInt = -2 ^ (k - 1)) := by
    have := x.isLt
    rw [BitVec.xor_eq_zero_iff, ← BitVec.toNat_inj, BitVec.toInt_eq_toNat_cond]
    rcases hk with rfl | rfl <;> simp <;> omega
  rw [← this]; simp [Op.eval, W.ofBool]
theorem sat_sar (p : Int) (s : Nat) (hs : s < 63) (h : -2 ^ 63 ≤ p ∧ p < 2 ^ 63) : Op.eval .sar (BitVec.ofInt 64 p) (BitVec.ofNat 64 s) 0 = BitVec.ofInt 64 (p / 2 ^ s) := by
  simp only [Op.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), show min s 63 = s by omega]
  rw [← ofInt_sshr, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
theorem eval_halves {x y : BitVec k} (hk : k = 16 ∨ k = 32) (ha : a.eval sym nx reg ld = x.setWidth 64) (hb : b.eval sym nx reg ld = y.setWidth 64) :
    ((unlessLeast k a b (.nat (2 ^ (k - 1) - 1)) (doubledHigh k r (.op2 .mul (a.sext k) (b.sext k)))).eval sym nx reg ld).setWidth k = halves r x y := by
  have l : k ≤ 64 := by omega
  have R := sat_range (2 ^ (k - 1)) x.toInt y.toInt (by rcases hk with rfl | rfl <;> simp) x.le_toInt x.toInt_lt y.le_toInt y.toInt_lt
  have P : x.signExtend 64 * y.signExtend 64 = BitVec.ofInt 64 (x.toInt * y.toInt) := (ofInt_mul_s x y).symm
  have hp : x.toInt = -2 ^ (k - 1) ∧ y.toInt = -2 ^ (k - 1) → x.toInt * y.toInt = 2 ^ (k - 1) * 2 ^ (k - 1) := by rintro ⟨a, b⟩; rw [a, b, Int.neg_mul_neg]
  have v : (doubledHigh k r (.op2 .mul (a.sext k) (b.sext k))).eval sym nx reg ld = BitVec.ofInt 64 ((x.toInt * y.toInt + if r then 2 ^ (k - 2) else 0) / 2 ^ (k - 1)) := by
    unfold doubledHigh
    cases r <;> simp only [Bool.false_eq_true, if_false, if_true, eval_op2, eval_add, eval_nat, eval_sext l, ha, hb, wide_narrow _ l, op_mul, P, Int.add_zero]
    · exact sat_sar _ _ (by omega) (by rcases hk with rfl | rfl <;> omega)
    · rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, sat_sar _ _ (by omega) (by rcases hk with rfl | rfl <;> simp <;> omega)]; simp
  unfold unlessLeast halves satTo
  simp only [eval_mux, eval_op1, eval_xor, eval_nat, ha, hb, sat_least _ hk, v, Int.mul_assoc]
  generalize x.toInt * y.toInt = p at *
  by_cases c : x.toInt = -2 ^ (k - 1) ∧ y.toInt = -2 ^ (k - 1)
  · have := hp c
    simp only [c, not_true, if_false]
    rw [if_pos (by rcases hk with rfl | rfl <;> cases r <;> simp at * <;> omega)]
    rcases hk with rfl | rfl <;> rfl
  · rw [show ∀ u w : W, (if ¬ y.toInt = -2 ^ (k - 1) then u else if ¬ x.toInt = -2 ^ (k - 1) then u else w) = u from fun u w => by split; rfl; split; rfl; exact absurd ⟨by simp_all, by simp_all⟩ c,
      setWidth_ofInt _ l]
    have R2 := R.2.resolve_right c
    congr 1
    rcases hk with rfl | rfl <;> cases r <;> simp at * <;> (repeat' split) <;> omega

/-- WP.elems for rounds that may write FPSR -/
theorem WP.elemsQc {β : Type} {Q : β → St → Prop} {b : β} {N k n : Nat} {body : Int → β → SailM (ForInStep β)} (p : β → BitVec N) (g : Nat → BitVec k) (hn : n * k ≤ N) (t : Total σ)
    (hs : ∀ (e : Nat) b f, e < n → e * k + k ≤ N → ((e : Int) + 1) * k ≤ N → WP (body e b) (SailArm.set σ FPSR f)
      (fun r τ => (∃ f', τ = SailArm.set σ FPSR f') ∧ ∃ v, r = .yield v ∧ p v = BitVec.updateSubrange' (p b) (e * k) k (g e)) never)
    (q : ∀ v f, (∀ e < n, (p v).extractLsb' (e * k) k = g e) → Q v (SailArm.set σ FPSR f)) : WP (SailArm.rounds body n 0 b) σ Q F := by
  refine WP.rounds (fun j v τ => (∃ f, τ = SailArm.set σ FPSR f) ∧ ∀ e < j, (p v).extractLsb' (e * k) k = g e) n 0 ⟨⟨_, (set_get t _).symm⟩, nofun⟩ ?_ fun v τ ⟨⟨f, e⟩, h⟩ => e ▸ q v f h
  rintro j b τ hj ⟨⟨f, rfl⟩, h⟩
  have : (j + 1) * k ≤ n * k := Nat.mul_le_mul_right _ hj
  have c : ((j : Int) + 1) * k ≤ N := by exact_mod_cast Nat.le_trans this hn
  rw [Nat.add_mul] at this
  rw [Int.zero_add]
  refine (hs j b f hj (by omega) c).mono ?_
  rintro r τ ⟨x, v, rfl, e⟩
  refine ⟨v, rfl, x, fun i hi => ?_⟩
  rw [e]; rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | rfl
  · have : (i + 1) * k ≤ j * k := Nat.mul_le_mul_right _ l
    rw [Nat.add_mul] at this
    rw [slice_update_other _ _ (by omega), h i l]
  · exact slice_update_same _ _ (by omega)
theorem Regs.setFpsr {f : W} (R : Regs reg σ) : Regs (upd reg fpsrLoc f) (SailArm.set σ FPSR f) := by
  cases R
  constructor <;> simp only [sail_simp] <;> intros <;> first | exact upd_same | (rw [upd_ne (by loc_omega)]; solve_by_elim)
theorem Regs.fpsrLast {f : W} {z : BitVec 2048} {d : Nat} (R : Regs reg (SailArm.setZ σ d z)) : Regs (upd reg fpsrLoc f) (SailArm.setZ (SailArm.set σ FPSR f) d z) := by
  have : SailArm.setZ (SailArm.set σ FPSR f) d z = SailArm.set (SailArm.setZ σ d z) FPSR f := by
    unfold SailArm.setZ; rw [get_set_ne _ _ (by decide +kernel)]; unfold SailArm.set; dsimp only; congr 1
    ext r x; simp only [Std.ExtDHashMap.get?_insert]; split <;> split <;> try rfl
    rename_i a b; exact absurd ((eq_of_beq a).trans (eq_of_beq b).symm) (by decide +kernel)
  exact this ▸ R.setFpsr
theorem step_qc {sets : List (Loc × E)} : Micro.step { sets, undef := [fpsrLoc] } sym nx u s =
    some (⟨upd (setAll s.reg (sets.map fun p => (p.1, p.2.eval sym nx s.reg fun _ => 0))) fpsrLoc (u fpsrLoc), s.mem, nx⟩, ⟨s.rip, 0, 0, false, []⟩) := by
  simp [Micro.step, ours]
theorem BodyTo.via (b : BodyTo m' fs i off) (h : ∀ {T : Setup} σ, Cfg σ → (∀ f ∈ fs, f.holds T σ) → ∀ Q, WP m' σ Q never → WP m σ Q never) : BodyTo m fs i off :=
  fun _ _ _ _ _ _ _ L x y T σ M F A B => h σ M.sys.toCfg F _ (b _ _ _ _ _ _ _ L x y T σ M F A B)

set_option hygiene false in
macro "qc_loop " p:term:max g:term:max : tactic => `(tactic| (
  rw [step_qc] at h2; cases h2
  have h2 := trivial
  open_does
  have l : k ≤ 64 := by omega
  have k0' : 0 < k := by omega
  sail_run
  refine WP.elemsQc (N := N) (k := k) (n := N / k) $p $g (by rw [Nat.mul_comm, hb]; exact Nat.le_refl _) ht (fun e b f he he1 he2 => ?_) fun v f hv => ?_
  · sail_run! using [satQ_spec hk', rshr_spec hk']
    all_goals
      sail_closed
      exact ⟨⟨_, by first | rfl | exact set_set ..⟩, _, rfl, by simp [halves]⟩
  sail_run
  intros
  refine ⟨fun _ => f, _, step_qc, ?_⟩
  post_plain
  refine Regs.fpsrLast (Regs.vec hr (BitVec.isLt _) hN hk ‹_› fun j hj => Eq.trans ?_ (hv j hj).symm)
  have he : j * k + k ≤ 128 := by have := Nat.mul_le_mul_right k (show j + 1 ≤ N / k from hj); rw [Nat.add_mul, Nat.mul_comm (N / k), hb] at this; omega
  rw [vd_getD _ _ hj]
  exact eval_halves hk' (hr.el (BitVec.isLt _) hk he) (hr.el (BitVec.isLt _) hk (by omega))))

theorem xMulhV (d n m : BitVec 5) (r : Bool) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk' : k = 16 ∨ k = 32) :
    BodyTo (execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd d.toNat N (N / k : Nat) k m.toNat n.toNat r) []
      (.v3 (if r then .sqrdmulh else .sqdmulh) ⟨k, N / k⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  have hk : isEsize k := by unfold isEsize; omega
  have hb := arr_bits hN hk
  have h8 : (k == 8) = false := by simp; omega
  have h32 : ¬ 32 < k := by omega
  cases r <;> simp only [Bool.false_eq_true, if_false, if_true, A64.sem, vthree, v3el, v3narrow, h8, h32, Option.map_some, saturates] at h1 <;> vd_three
  · qc_loop (fun v => v.2.2.2.1) (fun e => halves false ((V σ n.toNat).extractLsb' (e * k) k) ((V σ m.toNat).extractLsb' (e * k) k))
  · qc_loop (fun v => v.2.2.2.1) (fun e => halves true ((V σ n.toNat).extractLsb' (e * k) k) ((V σ m.toNat).extractLsb' (e * k) k))
theorem mulhV (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U Q : BitVec 1) (ok : (size == 1#2 || size == 2#2) = true) :
    BodyTo (decode_sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd Rd Rn Rm size U Q) []
      (.v3 (if U == 1#1 then .sqrdmulh else .sqdmulh) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xMulhV _ _ _ _ _ _ (qBits_cases Q) (elt_size _ ok)) fun σ c _ K q => ?_
  vd_decode execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd

theorem xMulhEl (d n m : BitVec 5) (r : Bool) (N k I i : Nat) (hN : N = 64 ∨ N = 128) (hk' : k = 16 ∨ k = 32) (hI : I = 64 ∨ I = 128) (hi : i * k + k ≤ I) :
    BodyTo (execute_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd d.toNat N (N / k : Nat) k I i m.toNat n.toNat r) []
      (.v3el (if r then .sqrdmulh else .sqdmulh) ⟨k, N / k⟩ d.toNat n.toNat m.toNat i) none := by
  open_body
  have hk : isEsize k := by unfold isEsize; omega
  have hb := arr_bits hN hk
  have h8 : (k == 8) = false := by simp; omega
  have h32 : ¬ 32 < k := by omega
  have hi' : ((i : Int) + 1) * k ≤ I := by rw [Int.add_mul]; omega
  cases r <;> simp only [Bool.false_eq_true, if_false, if_true, A64.sem, vthreeEl, v3el, v3narrow, h8, h32, Option.map_some, saturates, isFloat, vd_mapM, vd_flat, vwrite, Arr.bits, hb,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h1 <;>
    (repeat first | (obtain ⟨_, ⟨-, rfl⟩, rfl⟩ := h1) | replace h1 := h1.2)
  · qc_loop (fun v => v.2.2.1) (fun e => halves false ((V σ n.toNat).extractLsb' (e * k) k) ((V σ m.toNat).extractLsb' (i * k) k))
  · qc_loop (fun v => v.2.2.1) (fun e => halves true ((V σ n.toNat).extractLsb' (e * k) k) ((V σ m.toNat).extractLsb' (i * k) k))
theorem mulhEl (Rd Rn : BitVec 5) (H op : BitVec 1) (Rm : BitVec 4) (M L : BitVec 1) (size : BitVec 2) (Q : BitVec 1) (ok : (size == 1#2 || size == 2#2) = true) :
    BodyTo (decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd Rd Rn H op Rm M L size Q) []
      (.v3el (if op == 1#1 then .sqrdmulh else .sqdmulh) ⟨sizeBits size, qBits Q / sizeBits size⟩ Rd.toNat Rn.toNat (eltReg Rm M size).toNat (eltIndex H M L size)) none := by
  refine .via (xMulhEl _ _ _ _ _ _ _ _ (qBits_cases Q) (elt_size _ ok) (qBits_cases H) (elt_fits H M L _ ok)) fun σ c _ K q => ?_
  elt_decode execute_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd

end SailArm
