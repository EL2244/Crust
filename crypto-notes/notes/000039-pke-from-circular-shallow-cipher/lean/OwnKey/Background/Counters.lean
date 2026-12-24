import OwnKey.Background.Blocks
import Shared.Probability.Part

/-! # The counters of counter mode rarely collide -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Function

variable {ι : Type} {m n : ℕ}

theorem Query.length_le (m_pos : 0 < m) (n_pos : 0 < n) : (q : Query m n) → q.length ≤ m * q.size
  | .message l _ =>
    ((Nat.le_mul_of_pos_right l n_pos).trans (Nat.le_add_left ..)).trans (Nat.le_mul_of_pos_left _ m_pos)
  | .key => (Nat.mul_one m).ge

/-- An adversary of size S has at most m S blocks encrypted. -/
theorem few_blocks [Fintype ι] {S : ℕ} (m_pos : 0 < m) (n_pos : 0 < n) {Q : ι → Query m n}
    (cheap : ∑ i, (Q i).size ≤ S) : ∑ i, (Q i).length ≤ m * S :=
  (Finset.sum_le_sum fun i _ => (Q i).length_le m_pos n_pos).trans (by rw [← Finset.mul_sum]; gcongr)

/-- The counter of each encrypted block, if the answer to query i starts with `r i`. -/
def counters (Q : ι → Query m n) (r : ι → Str n) (p : Σ i, Fin (Q i).length) : Str n := r p.1 ⊞ₙ bin n (p.2 + 1)

/-- Two counters in one answer differ, and two in different answers are independent. -/
theorem pr_counters_eq [Finite ι] {Q : ι → Query m n} (short : ∀ i, (Q i).length ≤ 2 ^ n)
    (p p' : Σ i, Fin (Q i).length) : ((unif _).pr fun r => counters Q r p = counters Q r p' ∧ p ≠ p') ≤ 1 / 2 ^ n := by
  classical
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := p'
  rcases eq_or_ne i' i with rfl | other
  · refine (Law.pr_eq_zero _ fun r ⟨collide, differ⟩ => differ ?_).trans_le (by positivity)
    have offsets : bin n j = bin n j' := residue_injective (by simpa [counters] using congrArg residue collide)
    exact congrArg _ (Fin.ext (bin_injOn (j.2.trans_le (short _)) (j'.2.trans_le (short _)) offsets))
  · refine (isPart_update i).pr_le fun r => le_trans (Law.pr_mono _ fun x ⟨collide, _⟩ => ?_)
      (pr_block_eq (r i' ⊞ₙ bin n (j' + 1) ⊟ₙ bin n (j + 1))).le
    simp only [counters, update_self, update_of_ne other] at collide
    rw [← collide, addMod_subMod_cancel]

/-- The birthday bound for the counters. -/
theorem pr_counters_collide [Fintype ι] (Q : ι → Query m n) :
    ((unif _).pr fun r => ¬Injective (counters Q r)) ≤ ((∑ i, (Q i).length : ℕ) : ℝ) ^ 2 / 2 ^ n := by
  rcases le_total (2 ^ n) (∑ i, (Q i).length) with many | few
  · refine (Law.pr_le_one ..).trans ((one_le_div (by positivity)).2 ?_)
    exact_mod_cast many.trans (Nat.le_self_pow two_ne_zero _)
  have short (i : ι) : (Q i).length ≤ 2 ^ n :=
    (Finset.single_le_sum (f := fun i => (Q i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans few
  simp only [not_injective_iff]
  refine (Law.pr_exists_le_card_mul_const _ fun p =>
    Law.pr_exists_le_card_mul_const _ (pr_counters_eq short p)).trans_eq ?_
  simp only [Fintype.card_sigma, Fintype.card_fin]
  ring

end OwnKey
