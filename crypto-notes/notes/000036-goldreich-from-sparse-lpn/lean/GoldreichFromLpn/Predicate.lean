import GoldreichFromLpn.Predicate.Reuse
import GoldreichFromLpn.Statements
import Shared.LinearAlgebra.GrowthTactic

/-!
# The predicate (Section 4)

At every input of the vote, samples can be reused so that any `r` errors leave its value unchanged. There is no
probability in this.
-/

namespace GoldreichFromLpn
open Complexity Cryptography Filter Finset

variable {k r : ℕ}

/-- In a tall enough tree, the gap between `2 ^ h` and `3 ^ h` outweighs any polynomial in `h`. -/
theorem height_spec (k r : ℕ) : 6 * r * k * (2 ^ height k r * (height k r + 1) ^ Nat.log 2 r) ≤ 3 ^ height k r := by
  have tall (c l : ℕ) : ∀ᶠ h : ℕ in atTop, c * (2 ^ h * (h + 1) ^ l) ≤ 3 ^ h := by growth
  exact Nat.sInf_mem (s := {h | 6 * r * k * (2 ^ h * (h + 1) ^ Nat.log 2 r) ≤ 3 ^ h}) (tall _ _).exists

theorem leastPrime_spec (N : ℕ) : sInf {p | p.Prime ∧ N ≤ p} ∈ {p | p.Prime ∧ N ≤ p} :=
  Nat.sInf_mem ((Nat.exists_infinite_primes N).imp fun _ => And.symm)

theorem voters_spec (k : ℕ) (hr : 1 ≤ r) :
    ∃ p, p.Prime ∧ 3 ^ height k r ≤ p ∧ voters k r + 1 = 2 * (2 * r * p + r) := by
  refine ⟨_, (leastPrime_spec _).1, (leastPrime_spec _).2, ?_⟩
  rw [voters, Nat.sub_add_cancel (by omega)]
  ring

theorem odd_voters (k : ℕ) (hr : 1 ≤ r) : Odd (voters k r) := by
  obtain ⟨p, -, -, eq⟩ := voters_spec k hr
  exact Nat.odd_iff.2 (by omega)

/-- **Proposition 4.2.** -/
theorem vote_tolerates_errors : VoteToleratesErrors := by
  refine fun k hk r hr => ⟨odd_voters k hr, ?_⟩
  have odd := odd_voters k hr
  have tall := height_spec k r
  obtain ⟨p, prime, hp, hT⟩ := voters_spec k hr
  generalize voters k r = T, height k r = h at *
  -- The tree has many disjoint sensitive blocks, and a few coordinates meet all those of size at most `r`.
  have blocks := sortTree_hasBlocks h
  have hitting := (sortTree_hasHittingSet h (Nat.log 2 r)).mono (Nat.lt_pow_succ_log_self one_lt_two r) le_rfl
  have pos : 0 < 2 ^ h * (h + 1) ^ Nat.log 2 r := by positivity
  generalize 2 ^ h * (h + 1) ^ Nat.log 2 r = F at *
  have short : 2 * r ≤ p :=
    calc 2 * r = 2 * r * 1 * 1 := by ring
      _ ≤ 6 * r * k * F := by gcongr <;> omega
      _ ≤ p := tall.trans hp
  have enough : T * F * (k - 1) ≤ 3 ^ h * p :=
    have : r ≤ r * p := Nat.le_mul_of_pos_right r prime.pos
    calc T * F * (k - 1) ≤ 6 * r * p * F * k := by gcongr <;> [linarith; omega]
      _ = 6 * r * k * F * p := by ring
      _ ≤ 3 ^ h * p := Nat.mul_le_mul_right p tall
  intro c
  by_cases close : 2 * r * p ≤ #(supporters (sortTree h) c (vote h T c))ᶜ
  · obtain ⟨layout⟩ := nonempty_layout blocks hitting prime short hp enough close
    exact layout.tolerates odd
  · rw [card_compl, Fintype.card_fin, vote] at close
    exact tolerates_of_lopsided odd (by omega)

theorem balanced_predicate (hk : 2 ≤ k) (hr : 1 ≤ r) : Balanced (predicate k r) :=
  (balanced_vote _ (odd_voters k hr)).compose (balanced_parity (Nat.mul_pos (by omega) (by omega)))

end GoldreichFromLpn
