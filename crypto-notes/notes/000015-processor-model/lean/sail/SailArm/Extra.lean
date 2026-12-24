import SailArm.VdMove
/-! # ins of an element, fmov between x and d -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

theorem xInsEl (d n : BitVec 5) (N k i j : Nat) (hN : N = 64 ∨ N = 128) (hk : isEsize k) (hj : j * k + k ≤ N) :
    Body (execute_aarch64_instrs_vector_transfer_vector_insert d.toNat i k N n.toNat j) [] (.insEl k d.toNat i n.toNat j) none := by
  open_body
  have hk' : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := hk
  simp [A64.sem, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  have b (j) (h : j < 128 / k) : j * k + k ≤ 128 := by rcases hk with rfl | rfl | rfl | rfl <;> omega
  have b1 := b i (by omega)
  have b2 : ((i : Int) + 1) * k ≤ (128 : Nat) := by rw [Int.add_mul, Int.one_mul]; exact_mod_cast b1
  have b4 : ((j : Int) + 1) * k ≤ N := by rw [Int.add_mul, Int.one_mul]; exact_mod_cast hj
  have b5 : j * k + k ≤ 128 := by omega
  sail_run
  post_plain
  refine hr.vec (BitVec.isLt _) (.inr rfl) hk ‹_› fun e he => ?_
  have b3 := b e he
  by_cases c : e = i
  · subst c; ours_simp [hr.el (hk := hk), wide_narrow, slice_update_same]
  · have : e * k + k ≤ i * k ∨ i * k + k ≤ e * k := by rcases hk with rfl | rfl | rfl | rfl <;> omega
    ours_simp [c, hr.el (hk := hk), wide_narrow, slice_update_other]
def insBits (imm4 : BitVec 4) : Nat := if imm4.extractLsb' 3 1 = 1#1 then 128 else 64
theorem ins_src : ∀ imm4 : BitVec 4, ((imm4.extractLsb' 0 4).toNat = imm4.toNat >>> 0 ∧ (imm4.extractLsb' 1 3).toNat = imm4.toNat >>> 1 ∧ (imm4.extractLsb' 2 2).toNat = imm4.toNat >>> 2 ∧
    (imm4.extractLsb' 3 1).toNat = imm4.toNat >>> 3) ∧ ∀ imm5, imm4.toNat >>> vdLog imm5 * vdEl imm5 + vdEl imm5 ≤ insBits imm4 := by decide
set_option maxRecDepth 20000 in
theorem insEl (Rd Rn : BitVec 5) (imm4 : BitVec 4) (imm5 : BitVec 5) (ok : (imm5.extractLsb' 0 4 != 0#4) = true) :
    Body (decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert Rd Rn imm4 imm5) []
      (.insEl (vdEl imm5) Rd.toNat (vdIdx imm5) Rn.toNat (imm4.toNat >>> vdLog imm5)) none := by
  refine .via (xInsEl _ _ (insBits imm4) _ _ _ (by unfold insBits; split <;> simp) (vd_el imm5) ((ins_src imm4).2 imm5)) fun σ c _ K q => ?_
  have e := vd_lsb imm5 (by simpa using ok)
  obtain ⟨a0, a1, a2, a3⟩ := vd_idx imm5
  obtain ⟨c0, c1, c2, c3⟩ := (ins_src imm4).1
  unfold vdEl vdIdx insBits at q
  rcases bv1 (imm4.extractLsb' 3 1) with t | t <;> rcases vd_log imm5 with h | h | h | h <;> rw [h] at e q <;>
    first | rw [← a0, ← c0] at q | rw [← a1, ← c1] at q | rw [← a2, ← c2] at q | rw [← a3, ← c3] at q
  all_goals
    rw [t] at q
    try rw [show imm4.extractLsb' 0 4 = imm4 by ext; simp] at q
    sail_run [e, t] until [execute_aarch64_instrs_vector_transfer_vector_insert]
    exact q

@[sail_spec] theorem fpcrRead_spec (h : Cfg σ) (q : ∀ v, Q v σ) : WP (FPCR_read ()) σ Q F := by sail_run! <;> apply q
@[sail_spec] theorem merging_spec (h : Cfg σ) (q : ∀ v, Q v σ) : WP (IsMerging x) σ Q F := by sail_run! [h.sm] <;> apply q
theorem fmovGen (Rd Rn : BitVec 5) (opcode : BitVec 3) (rmode ftype : BitVec 2) (sf : BitVec 1)
    (ok : (sf == 1#1 && ftype == 1#2 && rmode == 0#2 && (opcode == 6#3 || opcode == 7#3)) = true) :
    Body (decode_fmov_float_gen_aarch64_instrs_float_convert_int Rd Rn opcode rmode ftype sf) [] (.fmovGen (opcode == 7#3) Rd.toNat Rn.toNat) none := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl | rfl⟩ := ok
  all_goals
    open_body
    simp [A64.sem, ours] at h1
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    post_plain
    ours_simp [hr.rd, hr.lane]
  · exact hr.setX Rd.isLt (slice_zero _)
  · rename_i hz; refine hr.setZ Rd.isLt ?_ ?_ <;> rw [hz] <;> ext i hi <;> simp [← BitVec.getLsbD_eq_getElem, hi, show i < 128 by omega]

end SailArm
