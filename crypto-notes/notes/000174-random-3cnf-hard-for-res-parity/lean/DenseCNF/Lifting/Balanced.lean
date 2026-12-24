import DenseCNF.Lines
import Shared.Probability.Basic
/-!
# Balanced bit strings (Section 11.1)
-/
namespace DenseCNF.Blocks
open Finset Function
variable {Bit : Type}

/-- The bits other than `marked` are `κ`-balanced: no nonzero form in them takes a value with probability above
`1 - κ`. -/
def Balanced (κ : ℝ) (marked : Bit) (ν : Law (Bit → Bool)) : Prop :=
  ∀ s : Finset Bit, s.Nonempty → marked ∉ s → ∀ c : 𝔽₂, ν.pr (fun x => ∑ j ∈ s, bit (x j) = c) ≤ 1 - κ

variable [DecidableEq Bit] {κ : ℝ} {marked : Bit} {s : Finset Bit}

theorem sum_update_of_notMem (h : marked ∉ s) (x : Bit → Bool) (b : Bool) :
    ∑ j ∈ s, bit (update x marked b j) = ∑ j ∈ s, bit (x j) :=
  sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj h)]

theorem sum_update_of_mem (h : marked ∈ s) (x : Bit → Bool) (b : Bool) :
    ∑ j ∈ s, bit (update x marked b j) = bit b + ∑ j ∈ s.erase marked, bit (x j) := by
  rw [← add_sum_erase _ _ h, sum_update_of_notMem (notMem_erase _ _), update_self]

/-- With a fair coin for the marked bit, all the bits together are balanced. -/
theorem Balanced.with_coin {ν : Law (Bit → Bool)} (h : Balanced κ marked ν) (hκ : κ ≤ 1 / 2) (hs : s.Nonempty)
    (c : 𝔽₂) : (ν.bind fun x => (unif Bool).map (update x marked)).pr (fun x => ∑ j ∈ s, bit (x j) = c) ≤ 1 - κ := by
  by_cases hm : marked ∈ s
  · refine ν.ex_le_const fun x => ?_
    simp only [Law.ex_map, ex_unif_bool, sum_update_of_mem hm]
    split_ifs with h₀ h₁
    · exact absurd (bit_injective (add_right_cancel (h₀.trans h₁.symm))) Bool.false_ne_true
    all_goals linarith
  · simpa [Law.pr_eq, sum_update_of_notMem hm] using h s hs hm c

variable [Fintype Bit]

/-- A nonzero form takes each value on at most half of all strings, since flipping one of its bits changes it. -/
theorem card_sum_eq_le (hs : s.Nonempty) (c : 𝔽₂) :
    2 * #{x : Bit → Bool | ∑ j ∈ s, bit (x j) = c} ≤ 2 ^ Fintype.card Bit := by
  obtain ⟨k, hk⟩ := hs
  have flip : Involutive fun x : Bit → Bool => update x k (!x k) := fun x => by simp
  have fewer : #{x : Bit → Bool | ∑ j ∈ s, bit (x j) = c} ≤ #{x : Bit → Bool | ¬∑ j ∈ s, bit (x j) = c} := by
    refine card_le_card_of_injOn _ (fun x hx => mem_filter.2 ⟨mem_univ _, fun same => ?_⟩) flip.injective.injOn
    rw [sum_update_of_mem hk, ← (mem_filter.1 hx).2, ← add_sum_erase _ _ hk] at same
    simpa using bit_injective (add_right_cancel same)
  have total := card_filter_add_card_filter_not (s := univ) fun x : Bit → Bool => ∑ j ∈ s, bit (x j) = c
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at total
  omega

/-- A uniform member of a large set of strings is balanced. -/
theorem balanced_of_large {A : Finset (Bit → Bool)} (hA : A.Nonempty)
    (large : 2 ^ Fintype.card Bit ≤ 2 * ((1 - κ) * #A)) : Balanced κ marked (unifOn A hA) := by
  intro s hs _ c
  have half : (2 * #{x ∈ A | ∑ j ∈ s, bit (x j) = c} : ℝ) ≤ 2 ^ Fintype.card Bit := mod_cast
    (Nat.mul_le_mul_left 2 (card_le_card (filter_subset_filter _ (subset_univ A)))).trans (card_sum_eq_le hs c)
  rw [pr_unifOn, div_le_iff₀ (Nat.cast_pos.2 hA.card_pos)]
  linarith

theorem balanced_unif (hκ : κ ≤ 1 / 2) : Balanced κ marked (unif (Bit → Bool)) := by
  rw [unif_eq_unifOn]
  refine balanced_of_large _ ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by linarith)

end DenseCNF.Blocks
