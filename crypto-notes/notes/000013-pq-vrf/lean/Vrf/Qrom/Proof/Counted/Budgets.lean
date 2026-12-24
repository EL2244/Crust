import Vrf.Qrom.Proof.Counted.Closed
/-! # Budgets and Adds -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Quantum
variable {Q α : Type} {R : Q → Type} {S : Regs} {a o : Q → Bool} {j : ℕ}

/-- A layer that costs nothing becomes classical calls at every input and one permutation. -/
theorem budget_tree {t : Tree S Q R α} {q d h} (u : Budget a o j t q d h) :
    ∃ t' : Tree S Q R α, t'.Caps o (Reads a o · j) q d h ∧ ∀ ψ, Same (t.shadow ψ) (t'.shadow ψ) := by
  induction t generalizing q d h with
  | ret b => exact ⟨.ret b, trivial, fun _ => .refl _⟩
  | draw p k ih =>
    have : ∀ b, ∃ t' : Tree S Q R α, b ∈ p.support → t'.Caps o (Reads a o · j) q d h ∧ ∀ ψ, Same ((k b).shadow ψ) (t'.shadow ψ) :=
      fun b => if hb : b ∈ p.support then let ⟨t', v⟩ := ih b (u b hb); ⟨t', fun _ => v⟩ else ⟨k b, fun v => (hb v).elim⟩
    choose k' hk using this
    exact ⟨.draw p k', fun b hb => (hk b hb).1, fun ψ => .draw p fun b hb => (hk b hb).2 ψ⟩
  | ask x k ih =>
    choose k' hk e using fun r => ih r (u.2 r)
    exact ⟨.ask x k', ⟨u.1, hk⟩, fun ψ => .ask x fun r => e r ψ⟩
  | act m op k ih =>
    choose k' hk e using fun i => ih i (u.2 i)
    exact ⟨.act m op k', ⟨u.1, hk⟩, fun ψ => .draw _ fun i _ => e i _⟩
  | layer l f k ih =>
    rcases u with ⟨free, u⟩ | ⟨hf, hq, hd, u⟩ <;> obtain ⟨k', hk, e⟩ := ih u
    · refine ⟨after (every f) fun v => Unrolled.step (shiftPerm l v) k', caps_after.2 (Law.spends_of_calls
        (calls_every fun x => (free x).calls) (by simp) fun v m hm => Unrolled.caps_step (shiftPerm l v).injective
          (hk.mono (fun _ u => u) le_rfl le_rfl (by simpa using hm))), fun ψ => ?_⟩
      rw [shadow_after]
      exact Same.bind (.refl _) fun v => (e _).trans fun _ g s => (Unrolled.law_step g _ k' ψ s).symm
    · exact ⟨.layer l f k', ⟨hf, hq, hd, hk⟩, fun ψ => Same.bind (.refl _) fun v => e _⟩
theorem budgets : Budgets := fun _ _ _ _ _ _ _ _ _ _ _ _ hψ u =>
  let ⟨_, c, e⟩ := budget_tree u; counted_tree hψ c (e _)

theorem work_nonneg (q d c : ℝ) : 0 ≤ Core.work q d c := sq_nonneg _
theorem adds : Adds := by
  intro ι _ qs ds hs ε q d h hq hd hh hε
  have first : ∑ i, Core.work (qs i) (ds i) (hs i) ≤ Core.work q d h := by
    have m := sqrt_sum_add_sq_le Finset.univ (fun i => √(hs i : ℝ)) fun i => 2 * √((qs i : ℝ) * ds i)
    refine (Real.sqrt_le_iff.1 (m.trans (add_le_add (Real.sqrt_le_sqrt ?_) ?_))).2
    · rw [Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast hh
    · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      simp only [mul_pow]
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      gcongr
      have : ∑ i, qs i * ds i ≤ q * d := (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hd i)).trans
        (by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hq)
      exact_mod_cast this
  exact ⟨first, (sum_sqrt_mul_le _ _ _ (fun _ _ => work_nonneg ..) fun i _ => hε i).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right first (Finset.sum_nonneg fun i _ => hε i)))⟩
end Vrf.Qrom
