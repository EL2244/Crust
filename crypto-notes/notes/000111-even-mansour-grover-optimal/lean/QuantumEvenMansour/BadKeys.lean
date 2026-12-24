import QuantumEvenMansour.BadKeys.Cuckoo
import QuantumEvenMansour.BadKeys.ThreeRounds

/-! # Cuckoo hashing picks the bad keys

For each interval, the chains through its inner rounds are stored in a hash table whose buckets are their endpoints
(`Items`). A key is bad if one of its chains does not fit (`Stash`, `Cuckoo`), so that few other keys have a long chain at
any one point. The database is almost always sparse (`Sparse`); then few buckets are full (`FewChains`), and a random new
entry hardly raises the overflow (`Growth`). A rule that changes so slowly almost commutes with compression (`Commutator`,
`Rule`). -/

namespace QuantumEvenMansour
open BadKeys
open Fintype (card)
variable {ρ X Key σ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Key]
  [Nonempty Key] [Fintype σ] {w n t : ℕ}

/-- The bad keys of one interval: none for `w` = 3, buckets of size O(n³) for `w` = 4, and buckets of size one for
`w` = 6. -/
theorem BadKeys.exists_badRule {round : ℕ → ρ} {k : Key → ℕ → X} (size : card X = 2 ^ n) (few : Few X t)
    (distinct : ∀ i < w, ∀ j < w, round i = round j → i = j) (suitable : Suitable w k) :
    ∃ bad, IsBadRule w round k t (1000 * eta w n (card Key) t) bad := by
  classical
  have hn := few.one_le_bits size
  have cube : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ (Nat.one_le_cast.2 hn)
  have blocks : (2 : ℝ) ^ n = card X := by exact_mod_cast size.symm
  have nonneg : (0 : ℝ) ≤ t ^ 2 / card X := by positivity
  have small : (t ^ 2 / card X : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast few.sq_le) (Nat.cast_nonneg _)
  obtain ⟨rfl, uniform⟩ | ⟨rfl | rfl, injective⟩ := suitable
  · refine ⟨_, (isBadRule_three round few uniform).weaken ?_⟩
    rw [eta, ite_eq_left rfl, blocks]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · refine ⟨_, (isBadRule_cuckoo le_rfl size hn few distinct injective (fun _ => Tame.room_four) (by omega)).weaken ?_⟩
    rw [eta, ite_eq_right (by norm_num), ite_eq_left rfl, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    push_cast
    rw [show (2 * t * (5 * t) / card X : ℝ) = 10 * (t ^ 2 / card X) by ring]
    linarith
  · refine ⟨_, (isBadRule_cuckoo (by norm_num) size hn few distinct injective (fun _ => Tame.room_six)
      (Nat.le_mul_of_pos_left t (by omega))).weaken ?_⟩
    rw [eta, ite_eq_right (by norm_num), ite_eq_right (by norm_num), blocks, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    push_cast
    rw [show (2 * t * ((384 * n ^ 3 + 2) * t) / card X : ℝ) = (768 * n ^ 3 + 4) * (t ^ 2 / card X) by ring, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_right cube nonneg]

/-- **Proposition 11.3**, for any family of intervals. -/
theorem exists_goodRule {round : σ → ℕ → ρ} {key : σ → Key → ℕ → X} (size : card X = 2 ^ n) (few : Few X t)
    (distinct : ∀ s, ∀ i < w, ∀ j < w, round s i = round s j → i = j) (suitable : ∀ s, Suitable w (key s)) :
    ∃ good, IsGoodRule w round key t (8000 * card σ * eta w n (card Key) t) good := by
  choose bad rule using fun s => exists_badRule size few (distinct s) (suitable s)
  rw [show 8000 * card σ * eta w n (card Key) t = 8 * card σ * (1000 * eta w n (card Key) t) by ring]
  exact ⟨_, isGoodRule_of_badRules rule⟩

end QuantumEvenMansour
