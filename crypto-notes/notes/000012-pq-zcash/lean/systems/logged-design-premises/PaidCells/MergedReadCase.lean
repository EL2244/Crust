import PaidCells.MergedReadPremises
import PaidCells.WitnessBytes
import PaidCells.MixedHashGood
/-! The closed statement: one toy meets the premises of both_read and mines a merged payment. -/
open Classical
namespace MergedToy.OnCells
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan
  WitnessLedger LoggedLedger.NarrowNodeRig PaidCells
open GroupKit (k0)
/-- **Non-vacuity at a toy**: at every row with merging and K ≥ 403, and every n from 2^102 to the row's bound. TOY: a linear permutation; one slot over one pair; the group's equations pin its ports and the relation at one fixed witness, which constant forms give. -/
theorem merged_read (r : NRow) (row : r ∈ srows) (K0 : 403 ≤ r.K) (n : ℕ) (lo : 2 ^ 102 ≤ n) (hi : (n : ℝ) ^ 10 ≤ 2 ^ r.bits) :
    ∃ a : Read.Both, a.r = r ∧ a.n = n ∧ Pays2 a := by
  obtain ⟨B, K', K1, K, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, π, dj, lw, h, mk, rc⟩ := full_mixed
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  obtain ⟨-, ⟨ek⟩, ⟨rd⟩⟩ := ser_exists T.p 12
  let rd' := rd.trans (Equiv.addRight (T.Fk.fn (ek k0) - rd (PayingToy.num 48 0)))
  let a : PayingToy.Lnk K := ⟨fun k => T.Pk.fn (ek k), fun z => rd'.symm (T.Fk.fn (ek z)), rd', 0, k0, k0⟩
  have g := sp_good a (rd'.symm_apply_eq.2 (add_sub_cancel _ _).symm)
  obtain ⟨s, hw⟩ := wit_bytes spH a
  exact case_met r (PayingToy.led g 0) (ek := ek) ⟨⟨fun _ => rfl, fun _ => rd'.apply_symm_apply _, dj⟩, fun s => (congrFun h (31, s)).symm⟩
    PayingToy.pb0 rfl lw mk rc (PayingToy.led_real g 0) hw (fun qs u => g.cs (PayingToy.short_sub _ (.inl rfl) rfl rfl PayingToy.nil_sub
      (List.forall_mem_singleton.2 fun x m => (List.mem_cons.1 (u x m)).elim (fun e => e ▸ .head _) id))) row K0 n lo hi
/-- The toy at the figure of 111 bits: n = 2^111, probability 1/2. -/
theorem paid_read_111 : ∃ a : Read.Both, a.n = 2 ^ 111 ∧ a.r.level = 1 / 2 ∧ Pays2 a := by
  obtain ⟨a, e, t, s⟩ := merged_read s35_60_1a (.head _) (by decide) (2 ^ 111) (by norm_num) (by
    rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide))
  exact ⟨a, t, e ▸ pow_one (2 : ℝ) ▸ rfl, s⟩
end MergedToy.OnCells
#print axioms MergedToy.OnCells.merged_read
#print axioms MergedToy.OnCells.paid_read_111
