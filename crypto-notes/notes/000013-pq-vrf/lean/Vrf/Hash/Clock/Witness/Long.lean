import Vrf.Hash.Clock.Proof.Long
import Vrf.Hash.Clock.Witness.Needs
/-! Pins of the digits, and owners with 13 chains of 1,024 values that lose. -/
noncomputable section
namespace Vrf.Hash.Clock.Long
open Classical Common Function Finset Vrf.Ahead Runs

theorem cases : Cases := by
  intro n h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  obtain rfl | rfl | rfl := h
  · exact ⟨⟨⟨13, 10, 0, by decide, by decide⟩, 1, 0, 0, 0, by decide, by decide, by decide, by decide⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨⟨13, 10, 2, by decide, by decide⟩, 1024, 3, 13, 13, by decide, by decide, by decide, by decide⟩, rfl, rfl, rfl⟩
  · exact ⟨longs 13, rfl, rfl, rfl⟩
theorem digit_val {n k : ℕ} (x : Fin n → Fin k) (i : Fin n) :
    (∑ j : Fin n, k ^ (n - 1 - j : ℕ) * (x j : ℕ)) / k ^ (n - (i + 1)) % k = x i := by
  have := congrArg (fun y => (y i.rev : ℕ)) (finFunctionFinEquiv.symm_apply_apply fun j => x j.rev)
  simp only [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_apply, Fin.rev_rev, Chains.sum_rev, Fin.val_rev] at this
  exact this
theorem reads : Reads := by
  refine ⟨fun c => PMF.ext fun d => ?_, fun x => funext fun i => Fin.ext ?_, rfl, rfl, rfl, by decide +kernel⟩
  · rw [← mean_ind_eq, ← mean_ind_eq (unif _), mean_map, ← U_eq, ← U_eq]; exact c.mean_read fun a => ind (a = d)
  · have l : (i : ℕ) < 16 := i.2
    have e : 2 ^ (256 - 8 * (i + 1 : ℕ)) = 256 ^ (32 - (i + 1 : ℕ)) := by
      rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; congr 1; omega
    have := digit_val x ⟨i, by omega⟩
    rw [← e] at this; exact this
theorem sums : Sums := ⟨fun _ => .rfl, fun _ => .rfl⟩
theorem broken : Broken := fun X e => by
  have b : 1 - 2 ^ (-1099 : ℝ) ≤ 1 - 2 * (miss (longs 13).c ^ (longs 13).tries).toReal := by
    have a : (miss (longs 13).c ^ (longs 13).tries).toReal < _ := miss_21
    have : (2 : ℝ) ^ (-1099 : ℝ) = 2 * 2 ^ (-1100 : ℝ) := by rw [mul_comm, ← Real.rpow_add_one two_ne_zero]; norm_num
    linarith
  have k : ∀ S, Lost (X := X) (s := longs 13) S → Loses (2 ^ 22) S := fun S ⟨A, c, p⟩ =>
    ⟨A, fun i => Law.calls_mono (c i) (by decide), b.trans p⟩
  obtain ⟨A, c, p⟩ := wound e (by decide) (by decide) rfl
  exact ⟨k _ (late_lost e (by decide)), k _ (rolled_lost e (by decide) (by decide)), k _ (shared_lost e (by decide) (by decide)),
    A, fun i => Law.calls_mono (c i) (by decide), b.trans p⟩
end Vrf.Hash.Clock.Long
