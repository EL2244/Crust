import LpnObfuscation.Pads.Pairs
import LpnObfuscation.Pads.Rank
import Shared.Probability.Concentration.Moments

/-! # Rare errors have low rank in every block (Lemma 9.2)

At the rate `2 ^ -(f + 1)`, a block of `2 ^ f` entries has `J` or more errors with probability at most `2 ^ -J`. So every
block has few errors, and their number bounds its rank. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Finset

variable {G : GateSet} {n f k J L : ℕ}

namespace Block
variable (B : Block n f)

theorem row_injective : Function.Injective fun y : (B.left → F2) × (B.right → F2) => B.row y.1 y.2 := fun y y' h => by
  have bit (i : Fin n) := congrFun (congrArg Prod.snd h) i
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [row] using bit i
  · simpa [row, disjoint_right.1 B.disjoint i.2] using bit i

/-- The set of the rows of a block. -/
def rows : Finset (Row n) := univ.map ⟨_, B.row_injective⟩

theorem card_rows : #B.rows ≤ 2 ^ f := by simpa [rows, ← pow_add] using two_pow_le B.small

/-- The number of ones that `N` has in the block. -/
def errors (N : Table n) : ℕ := #{r ∈ B.rows | N r B.column = 1}

theorem rank_le_errors (N : Table n) : (B.of N).rank ≤ B.errors N := by
  rw [errors, rows, filter_map, card_map]
  exact rank_le_card_ones (B.of N)

theorem pr_many_errors {N : Law (Table n)} (rare : ErrorsAreRare N (1 / 2 ^ (f + 1))) (J : ℕ) :
    (N.pr fun N => J ≤ B.errors N) ≤ 1 / 2 ^ J :=
  calc (N.pr fun N => J ≤ B.errors N) ≤ (#B.rows).choose J * (1 / 2 ^ ((f + 1) * J)) :=
        N.pr_le_card_le_choose_mul B.rows (fun r N => N r B.column = 1) fun Y _ card => by
          rw [pow_mul, ← one_div_pow, ← card]; exact rare _ Y
    _ ≤ 1 / 2 ^ J := mul_inv_two_pow_le (a := f * J) (by grw [Nat.choose_le_pow, B.card_rows, pow_mul]) (le_of_eq (by ring))

/-- A block is named by `5 n` bits. -/
theorem name_injective : Function.Injective fun B : Block n f => (B.column, B.corner, B.left, B.right) := by
  rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl

instance : Fintype (Block n f) := .ofInjective _ name_injective

theorem card_le : Fintype.card (Block n f) ≤ 2 ^ (5 * n) :=
  (Fintype.card_le_of_injective _ name_injective).trans_eq (by simp; ring)

end Block

/-- **Low rank plus rare errors is low rank at two scales.** -/
theorem HasPair.two_scales (h : HasPair G n k (1 / 2 ^ (f + 1)) (2 ^ (L + 1)) (1 / 2 ^ (L + 1)))
    (hJ : L + 1 + 5 * n ≤ J) : HasTwoScaleMatrix G n f k J L := by
  classical
  obtain ⟨π, rank, rare, hidden⟩ := h
  let Crowded (N : Table n) := ∃ B : Block n f, J ≤ B.errors N
  have unlikely : (π.map Prod.snd).pr Crowded ≤ 1 / 2 ^ (L + 1) :=
    (Law.pr_exists_le_card_mul_const _ fun B : Block n f => B.pr_many_errors rare J).trans
      (mul_inv_two_pow_le Block.card_le hJ)
  -- If some block is crowded, drop the noise altogether.
  refine ⟨π.map fun x => x.1 + if Crowded x.2 then 0 else x.2, LooksUniform.of_rarely_ne hidden ?_, fun M hM => ?_⟩
  · exact le_trans (Law.pr_mono π fun x differs => by_contra fun h => differs (by rw [ite_eq_right h])) unlikely
  · obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hM
    refine ⟨x.1, _, rfl, rank x hx, fun B => (B.rank_le_errors _).trans ?_⟩
    split_ifs with h
    · simp [Block.errors]
    · exact (not_le.1 fun many => h ⟨B, many⟩).le

end LpnObfuscation
