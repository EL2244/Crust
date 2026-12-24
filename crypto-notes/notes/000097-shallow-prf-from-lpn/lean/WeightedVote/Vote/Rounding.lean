import WeightedVote.Vote.Basic
import Shared.Complexity.Bits.Binary

/-!
# The election is practically never close

After `R` doublings, the total takes no value with probability above `2 ^ (-R)`. So a few light coins are rounded away when
the sign is taken.
-/

namespace WeightedVote.Coins
open Complexity Cryptography

variable {N R T : ℕ}

/-- Fix all votes but one in each level. The remaining ones are the binary digits of the total, up to a change of scale. -/
theorem pr_total_eq_le (hT : 0 < T) (y : ℤ) : (unif (Fin R → Str T)).pr (total · = y) ≤ 1 / 2 ^ R := by
  let t : Fin T := ⟨0, hT⟩
  have part : IsPart (fun (v : Fin R → Str T) r => v r t) fun v u r => Function.update (v r) t (u r) :=
    ⟨by simp, by simp, by simp⟩
  refine part.pr_le fun v => ?_
  have digits (u : Str R) :
      total (fun r => Function.update (v r) t (u r)) = total (fun r => Function.update (v r) t 0) - 4 * num u := by
    have digit : ∀ b : F2, sign b = sign 0 - 2 * (b.val : ℕ) := by decide
    simp only [total, tally_update, num, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [digit (u r), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  obtain ⟨u₀, unique⟩ : ∃ u₀ : Str R, ∀ u : Str R, total (fun r => Function.update (v r) t (u r)) = y → u = u₀ := by
    refine ⟨bin R ((total (fun r => Function.update (v r) t 0) - y) / 4).toNat, fun u h => ?_⟩
    rw [digits] at h
    exact (bin_num u).symm.trans (congrArg _ (by omega))
  exact (Law.pr_mono _ unique).trans (by simp [pr_unif_eq])

/-- On every input, a margin of at most `T` is exponentially unlikely over the choice of the key. -/
theorem pr_close_election_le (hR : 0 < R) (hT : 0 < T) (x : Str N) :
    ((unif (Fin R → Fin T → Str N)).pr fun σ => |total fun r t => x ⬝ᵥ σ r t| ≤ T) ≤ (2 * T + 1) / 2 ^ R := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- On the input 0 the vote is unanimous.
    have landslide : 2 * T ≤ total fun (_ : Fin R) (_ : Fin T) => 0 := by
      simpa [total, tally] using Finset.single_le_sum (f := fun r : Fin R => (2 : ℤ) ^ (r.val + 1) * T)
        (fun _ _ => by positivity) (Finset.mem_univ ⟨0, hR⟩)
    rw [Law.pr_eq_zero]
    · positivity
    · simp only [zero_dotProduct, abs_le]
      omega
  · -- On any other input the votes are independent and uniform.
    have card : (Finset.Icc (-T : ℤ) T).card = 2 * T + 1 := by rw [Int.card_Icc]; omega
    calc _ = (unif (Fin R → Str T)).pr fun v => ∃ y ∈ Finset.Icc (-T : ℤ) T, total v = y :=
          (pr_unif_comp (law_votes hx) fun v => |total v| ≤ T).trans (Law.pr_congr _ fun v => by simp [abs_le])
      _ ≤ _ := Law.pr_exists_mem_le_card_mul _ _ fun y _ => pr_total_eq_le hT y
      _ = _ := by rw [card]; push_cast; ring

end WeightedVote.Coins
