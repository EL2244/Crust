import SailArm.VdArith
/-! # dup, ins, umov, rev64 -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem vd_narrow_tr (x : W) (h : k ≤ w) (l : w ≤ 64) : (tr k (tr w x)).setWidth k = x.setWidth k := by
  rw [tr, wide_narrow _ (by omega), tr, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ h]
theorem xVDup (d n : BitVec 5) (N k : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_transfer_integer_dup d.toNat N (N / k : Nat) k n.toNat) [] (.dupGen ⟨k, N / k⟩ d.toNat n.toNat) none := by
  open_body
  have hb := arr_bits hN hk
  have hk' : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := hk
  simp [A64.sem, vwrite, Arr.bits, hb, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  sail_run
  vec_loop (fun v => v) []
  ours_simp [eval_trunc, hr.rd, vd_narrow_tr]
theorem vd_el (imm5 : BitVec 5) : isEsize (vdEl imm5) := by unfold isEsize; revert imm5; decide
theorem vd_lsb : ∀ imm5 : BitVec 5, imm5.extractLsb' 0 4 ≠ 0#4 → LowestSetBit imm5 = vdLog imm5 := by decide +kernel
theorem vd_log (imm5 : BitVec 5) : vdLog imm5 = 0 ∨ vdLog imm5 = 1 ∨ vdLog imm5 = 2 ∨ vdLog imm5 = 3 := by revert imm5; decide
theorem vDup (Rd Rn imm5 : BitVec 5) (Q : BitVec 1) (ok : (imm5.extractLsb' 0 4 != 0#4 && (vdLog imm5 != 3 || Q == 1#1)) = true) :
    Body (decode_dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup Rd Rn imm5 Q) [] (.dupGen ⟨vdEl imm5, qBits Q / vdEl imm5⟩ Rd.toNat Rn.toNat) none := by
  refine .via (xVDup _ _ _ _ (qBits_cases Q) (vd_el imm5)) fun σ c _ K q => ?_
  simp only [Bool.and_eq_true, bne_iff_ne] at ok
  have e := vd_lsb imm5 ok.1
  have o := ok.2
  unfold vdEl at q
  rcases vd_log imm5 with h | h | h | h <;> rw [h] at e o q <;> rcases bv1 Q with rfl | rfl <;>
    first | (exact absurd o (by decide)) | (sail_run [e] until [execute_aarch64_instrs_vector_transfer_integer_dup]; exact q)

theorem xVIns (d n : BitVec 5) (k i : Nat) (hk : isEsize k) :
    Body (execute_aarch64_instrs_vector_transfer_integer_insert d.toNat 128 k i n.toNat) [] (.insGen k d.toNat i n.toNat) none := by
  open_body
  have hk' : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := hk
  simp [A64.sem, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  have b (j) (h : j < 128 / k) : j * k + k ≤ 128 := by rcases hk with rfl | rfl | rfl | rfl <;> omega
  have b1 := b i hh.2
  have b2 : ((i : Int) + 1) * k ≤ (128 : Nat) := by rw [Int.add_mul, Int.one_mul]; exact_mod_cast b1
  sail_run
  post_plain
  refine hr.vec (BitVec.isLt _) (.inr rfl) hk ‹_› fun j hj => ?_
  have b3 := b j hj
  by_cases e : j = i
  · subst e; ours_simp [eval_trunc, hr.rd, vd_narrow_tr, slice_update_same]
  · have : j * k + k ≤ i * k ∨ i * k + k ≤ j * k := by rcases hk with rfl | rfl | rfl | rfl <;> omega
    ours_simp [e, hr.el (hk := hk), wide_narrow, slice_update_other]
theorem vd_idx : ∀ imm5 : BitVec 5, (imm5.extractLsb' 1 4).toNat = imm5.toNat >>> (0 + 1) ∧ (imm5.extractLsb' 2 3).toNat = imm5.toNat >>> (1 + 1) ∧
    (imm5.extractLsb' 3 2).toNat = imm5.toNat >>> (2 + 1) ∧ (imm5.extractLsb' 4 1).toNat = imm5.toNat >>> (3 + 1) := by decide
theorem vIns (Rd Rn imm5 : BitVec 5) (ok : (imm5.extractLsb' 0 4 != 0#4) = true) :
    Body (decode_ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert Rd Rn imm5) [] (.insGen (vdEl imm5) Rd.toNat (vdIdx imm5) Rn.toNat) none := by
  refine .via (xVIns _ _ _ _ (vd_el imm5)) fun σ c _ K q => ?_
  have e := vd_lsb imm5 (by simpa using ok)
  unfold vdEl vdIdx at q
  obtain ⟨a0, a1, a2, a3⟩ := vd_idx imm5
  rcases vd_log imm5 with h | h | h | h <;> rw [h] at e q <;> first | rw [← a0] at q | rw [← a1] at q | rw [← a2] at q | rw [← a3] at q
  all_goals
    sail_run [e] until [execute_aarch64_instrs_vector_transfer_integer_insert]
    exact q

@[sail_spec] theorem vd_fp (h : Cfg σ) : CheckFPEnabled64 () σ = .ok () σ := WP.eq (by
  have a := h.fp1; have b := h.fp2
  cases e : inHost σ <;> cases e1 : feat σ .FEAT_VHE <;> cases e2 : _get_HCR_EL2_Type_E2H (get σ HCR_EL2) == 1#1 <;> simp [e, e1, e2] at a b <;>
  sail_run! [h.el, h.sm, h.fp3, *] <;> sail_rfl)
theorem xVUmov (d n : BitVec 5) (w N k i : Nat) (hk : isEsize k) (hw : w = 32 ∨ w = 64) (hN : N = 64 ∨ N = 128) (l : k ≤ w) (b1 : i * k + k ≤ N) :
    Body (execute_aarch64_instrs_vector_transfer_integer_move_unsigned d.toNat w k N i n.toNat) [] (.umov k d.toNat n.toNat i) none := by
  open_body
  have hk' : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := hk
  simp [A64.sem, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  have b2 : ((i : Int) + 1) * k ≤ N := by rw [Int.add_mul, Int.one_mul]; exact_mod_cast b1
  sail_run! <;> post_plain <;> ours_simp [hr.el (hk := hk)] <;> refine hr.setX d.isLt ?_ <;> ext j hj <;> simp [← BitVec.getLsbD_eq_getElem] <;> grind
theorem vd_umov : ∀ (imm5 : BitVec 5) (Q : BitVec 1), vdUmovOk imm5 Q = true → vdEl imm5 ≤ width (Q == 1#1) ∧ vdIdx imm5 * vdEl imm5 + vdEl imm5 ≤ qBits (imm5.extractLsb' 4 1) := by decide
theorem vUmov (Rd Rn imm5 : BitVec 5) (Q : BitVec 1) (ok : vdUmovOk imm5 Q = true) :
    Body (decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned Rd Rn imm5 Q) [] (.umov (vdEl imm5) Rd.toNat Rn.toNat (vdIdx imm5)) none := by
  refine .via (xVUmov _ _ _ _ _ _ (vd_el imm5) (width_cases (Q == 1#1)) (qBits_cases (imm5.extractLsb' 4 1)) (vd_umov _ _ ok).1 (vd_umov _ _ ok).2) fun σ c _ K q => ?_
  have := (by decide : ∀ x : BitVec 5, x ∈ (List.range 32).map (BitVec.ofNat 5)) imm5
  simp only [List.range, List.range.loop, List.map, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases bv1 Q with rfl | rfl <;> (repeat' rcases this with rfl | this) <;> (try subst this) <;>
    first | (exact absurd ok (by decide)) | (sail_run until [execute_aarch64_instrs_vector_transfer_integer_move_unsigned]; exact q)

theorem vRev (Rd Rn : BitVec 5) (o0 : BitVec 1) (size : BitVec 2) (U Q : BitVec 1) (ok : (o0 == 0#1 && U == 0#1 && size != 3#2) = true) :
    Body (decode_rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev Rd Rn o0 size U Q) [] (.vunary .rev64 false ⟨vdSize size, qBits Q / vdSize size⟩ Rd.toNat Rn.toNat) none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨rfl, rfl⟩, ok⟩ := ok
  open_body
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv1 Q with rfl | rfl <;> (try exact absurd ok (by decide)) <;>
    simp [A64.sem, vunary, vwrite, Arr.bits, Arr.ok, vdSize, qBits, ours] at h1
  all_goals
    subst h1
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    post_plain
    refine hr.vec (BitVec.isLt _) (by decide) (by unfold isEsize; decide) ‹_› fun j hj => ?_
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | omega | (rw [hr.el (BitVec.isLt _) (by decide) (by decide), wide_narrow _ (by decide)]; simp (disch := omega) only [sail_simp, seval])

end SailArm
