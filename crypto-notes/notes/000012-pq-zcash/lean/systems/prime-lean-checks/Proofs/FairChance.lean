import Mathlib
import LedgerSpec.IdealModel
import Proofs.ProofBase
/-! chance is a probability. -/
open Classical
namespace PrimeDesign
theorem avg_const (N : Nat) (h : 0 < N) (a : ℝ) : (∑ _i ∈ Finset.range N, a) / N = a := by
  have : (N : ℝ) ≠ 0 := by positivity
  simp; field_simp
theorem avg (a : ℝ) : (∑ _i ∈ Finset.range (2 ^ 256), a) / 2 ^ 256 = a := by
  have := avg_const (2 ^ 256) (Nat.two_pow_pos _) a; rwa [Nat.cast_pow, Nat.cast_ofNat] at this
theorem sum_one (N k : Nat) (hk : k < N) (P : Nat → Prop) (h : ∀ i, i < N → (P i ↔ i = k)) : (∑ i ∈ Finset.range N, if P i then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single k (fun i hi n => if_neg (mt (h i (Finset.mem_range.mp hi)).mp n)) fun n => absurd (Finset.mem_range.mpr hk) n,
    if_pos ((h k hk).mpr rfl)]
theorem num_toNat (w : W) : num w.toNat = w := by simp [num]
theorem num_iff (w : W) (i : Nat) (hi : i < 2 ^ 256) : num i = w ↔ i = w.toNat :=
  ⟨fun e => num_inj hi w.isLt (e.trans (num_toNat w).symm), fun e => e ▸ num_toNat w⟩
theorem fair : Fair := by
  refine ⟨fun α p => ?_, fun u w => ?_, fun u v n => ?_, fun u => ?_⟩
  · induction p with
    | done | fail => exact fun _ => if_pos trivial
    | ask u k ih =>
      intro tb; rw [Pg.whole, Pg.chance]; split
      · exact ih _ _
      · rw [Finset.sum_congr rfl fun i _ => ih (num i) _]; exact avg 1
    | sig _ _ _ _ k ih | say _ _ k ih => exact ih
  · rw [Pg.chance]
    exact congrArg (· / (2 : ℝ) ^ 256) (sum_one _ w.toNat w.isLt _ fun i hi => by simp only [lazy, List.lookup_cons_self, Option.getD_some, and_self]; exact num_iff w i hi)
  · have e : (v == u) = false := beq_false_of_ne n.symm
    have e' : (u == v) = false := beq_false_of_ne n
    rw [Pg.chance]
    refine (congrArg (· / (2 : ℝ) ^ 256) (Finset.sum_congr rfl fun i _ => ?_)).trans (avg _)
    rw [Pg.chance, List.lookup_cons, e]
    exact congrArg (· / (2 : ℝ) ^ 256) (sum_one _ (num i).toNat (num i).isLt _ fun j hj => by
      simp only [lazy, List.lookup_cons, e', BEq.rfl, Option.getD_some]; exact eq_comm.trans (num_iff _ j hj))
  · rw [Pg.chance]
    refine (congrArg (· / (2 : ℝ) ^ 256) (Finset.sum_congr rfl fun i _ => ?_)).trans (avg _)
    rw [Pg.chance, List.lookup_cons_self]
    exact if_pos rfl
end PrimeDesign
