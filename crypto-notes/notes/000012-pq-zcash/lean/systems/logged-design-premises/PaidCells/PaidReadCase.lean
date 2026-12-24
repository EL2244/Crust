import PaidCells.PaidReadPremises
import PaidCells.WitnessBytes
import PaidCells.MixedHashGood
/-! The closed statement: one toy meets the premises of stage1_read and mines a payment. -/
open Classical
namespace PaidCells
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan
  WitnessLedger LoggedLedger.NarrowNodeRig
open GroupKit (k0)
/-- **Non-vacuity at a toy**: at every row of stage 1 and every n from 2^102 to the row's bound. TOY: a linear permutation; one group a stub; the group's
equations pin its ports and the relation at one fixed witness, which constant forms give. -/
theorem paid_read (c : CRow) (row : c ∈ crows) (n : ℕ) (lo : 2 ^ 102 ≤ n) (hi : (n : ℝ) ^ 10 ≤ 2 ^ c.bits) : ∃ a : Read.One, a.c = c ∧ a.n = n ∧ Pays1 a := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, π, dj, lw, h, -⟩ := full_mixed
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  let rd' := rd.trans (Equiv.addRight (T.Fk.fn (ek k0) - rd (PayingToy.num 48 0)))
  let a : PayingToy.Lnk K := ⟨fun k => T.Pk.fn (ek k), fun z => rd'.symm (T.Fk.fn (ek z)), rd', 0, k0, k0⟩
  have g := sp_good a (rd'.symm_apply_eq.2 (add_sub_cancel _ _).symm)
  obtain ⟨s, hw⟩ := wit_bytes spH a
  exact case_met (D := PayingToy.led g 0) n0_60_1a_ok rfl (PayingToy.led_real g 0) (ek := ek) ⟨fun _ => rfl, fun _ => rd'.apply_symm_apply _, dj⟩
    (fun s => (congrFun h (31, s)).symm) rfl PayingToy.pb0 hw lw (fun qs u => g.cs (PayingToy.short_sub _ (.inl rfl) rfl rfl PayingToy.nil_sub
      (List.forall_mem_singleton.2 fun x m => (List.mem_cons.1 (u x m)).elim (fun e => e ▸ .head _) id))) c row n lo hi
/-- The toy at the figure of 120 bits: n = 2^120, probability 1/2. -/
theorem paid_read_120 : ∃ a : Read.One, a.n = 2 ^ 120 ∧ a.c.level = 1 / 2 ∧ Pays1 a := by
  obtain ⟨a, e, t, s⟩ := paid_read _ (.head _) (2 ^ 120) (by norm_num) (by
    rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact ⟨a, t, e ▸ rfl, s⟩
end PaidCells
#print axioms PaidCells.paid_read
#print axioms PaidCells.paid_read_120
