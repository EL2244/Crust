import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
open Finset
set_option linter.deprecated false
namespace LadderHypertree
section DigestFamilies
variable {Ω ν : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ν] [DecidableEq ν] {r : ℕ} (φ : Fin r → Ω → Finset ν)
def un (y : Fin r → Ω) : Finset ν := univ.biUnion fun i => φ i (y i)
/-- r signed valid digests after which each family has at most E covered digests -/
def good (E : ℕ) : Finset (Fin r → Ω) :=
  univ.filter fun y => ∀ i, (univ.filter fun ω => φ i ω ⊆ un φ y).card ≤ E
theorem good_set_bound (E : ℕ) : (good φ E).card ≤ E ^ r * 2 ^ Fintype.card ν := by
  refine (card_le_mul_card_image (f := un φ) _ (E ^ r) fun U hU => ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_univ _).trans (by simp)))
  obtain ⟨y0, h0, rfl⟩ := mem_image.1 hU
  refine (card_le_card (t := Fintype.piFinset fun i => univ.filter fun ω => φ i ω ⊆ un φ y0)
    fun y hy => ?_).trans ?_
  · simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hy ⊢
    intro i; rw [← hy.2]; exact subset_biUnion_of_mem (fun i => φ i (y i)) (mem_univ i)
  · rw [Fintype.card_piFinset]
    simpa using prod_le_pow_card univ _ E fun i _ => (mem_filter.1 h0).2 i
/-- cover ≤ 2^-l with probability ≥ 1/2 takes at least r l - 1 nodes -/
theorem good_set_bound_nodes (E l : ℕ) (h0 : 0 < Fintype.card Ω) (hE : E * 2 ^ l ≤ Fintype.card Ω)
    (hg : Fintype.card Ω ^ r ≤ 2 * (good φ E).card) : r * l ≤ Fintype.card ν + 1 := by
  have a := good_set_bound φ E
  have b := Nat.pow_le_pow_left hE r
  have c : 0 < E ^ r := by
    have := Nat.pow_pos (n := r) h0
    rcases Nat.eq_zero_or_pos (E ^ r) with h | h
    · rw [h] at a; omega
    · exact h
  rw [mul_pow, ← pow_mul] at b
  have : E ^ r * 2 ^ (l * r) ≤ E ^ r * 2 ^ (Fintype.card ν + 1) := by rw [pow_succ, ← mul_assoc]; omega
  rw [mul_comm]; exact (Nat.pow_le_pow_iff_right one_lt_two).1 (Nat.le_of_mul_le_mul_left this c)

/-- the hypotheses can be met with 2 r l nodes: two nodes for each bit of each child's digest -/
theorem good_all (r l : ℕ) : good (fun (i : Fin r) (ω : Fin l → Bool) => univ.image fun j => (i, j, ω j)) 1 = univ := by
  refine filter_true_of_mem fun y _ i => card_le_one.2 fun a ha b hb => ?_
  have : ∀ a : Fin l → Bool, (univ.image fun j => (i, j, a j)) ⊆
      un (fun (i : Fin r) (ω : Fin l → Bool) => univ.image fun j => (i, j, ω j)) y → a = y i := fun a h =>
    funext fun j => by simpa [un, eq_comm] using h (mem_image_of_mem _ (mem_univ j))
  rw [this a (mem_filter.1 ha).2, this b (mem_filter.1 hb).2]
end DigestFamilies

/-- Check j holds the signature σ j under the key in seat j of the tuple, on one message, and the first t seats
increase. Then t - f honest seats approved, or one of these signatures is under an honest seat that did not. -/
theorem quorum {AK Sig : Type} (Vf : AK → Sig → Prop) (ak : ℕ → AK) (t : ℕ) (seat : ℕ → ℕ) (σ : ℕ → Sig)
    (inc : StrictMonoOn seat (range t)) (ok : ∀ j < t, Vf (ak (seat j)) (σ j)) (bad appr : Finset ℕ) :
    t - bad.card ≤ (appr \ bad).card ∨ ∃ j < t, seat j ∉ bad ∧ seat j ∉ appr ∧ Vf (ak (seat j)) (σ j) := by
  refine or_iff_not_imp_right.2 fun n => ?_
  have a := card_le_card (show (range t).image seat \ bad ⊆ appr \ bad from fun i hi => by
    obtain ⟨h, c⟩ := mem_sdiff.1 hi
    obtain ⟨j, hj, rfl⟩ := mem_image.1 h
    have hj := mem_range.1 hj
    exact mem_sdiff.2 ⟨by_contra fun d => n ⟨j, hj, c, d, ok j hj⟩, c⟩)
  have b := le_card_sdiff bad ((range t).image seat)
  rw [card_image_of_injOn inc.injOn, card_range] at b
  omega

#print axioms good_set_bound_nodes
#print axioms good_all
#print axioms quorum
end LadderHypertree
