import AffineExtractors.Definitions
import Shared.Algebra.Polynomial.Roots

/-!
# Sharing the degrees

There are far more candidates than degrees, so each candidate gets a set of degrees, its slots. The slots of `z` are the
graph of the polynomial modulo `q` whose coefficients are the bits of `z`. Two graphs meet in few points. So among a few
candidates, each has a slot that none of the others uses: the sets form a cover-free family.
-/

namespace AffineExtractors.Election

open Finset Polynomial

variable {χ q p : ℕ}

/-- The value at `a` of the polynomial whose coefficients are the bits of `z`. -/
def valueAt (z : BitString χ) (a : ZMod q) : ZMod q := ∑ i, if z i = 0 then 0 else a ^ i.val

/-- The set `S_z`: the graph of that polynomial, with the points of the plane numbered below `q²`. -/
def slots (q : ℕ) [NeZero q] (z : BitString χ) : Finset ℕ := univ.image fun a : ZMod q => a.val * q + (valueAt z a).val

theorem lt_of_mem_slots [NeZero q] {z : BitString χ} (h : p ∈ slots q z) : p < q ^ 2 := by
  obtain ⟨a, -, rfl⟩ := mem_image.1 h
  calc a.val * q + (valueAt z a).val < (a.val + 1) * q := by linarith [(valueAt z a).val_lt]
    _ ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q a.val_lt

variable [Fact q.Prime]

theorem card_agree_le {z z' : BitString χ} (ne : z ≠ z') : #{a : ZMod q | valueAt z a = valueAt z' a} ≤ χ := by
  let bit (b : 𝔽₂) : ZMod q := if b = 0 then 0 else 1
  have same : ∀ a b : 𝔽₂, (a = 0 ↔ b = 0) → a = b := by decide
  have injective : Function.Injective bit := fun a b h => same a b (by simpa [bit] using congrArg (· = 0) h)
  have value (z : BitString χ) (a) : valueAt z a = (ofFn χ (bit ∘ z)).eval a := by
    simp [valueAt, ofFn_eq_sum_monomial, eval_finsetSum, bit]
  have degree (v : Fin χ → ZMod q) := natDegree_le_of_degree_le (ofFn_degree_lt v).le
  simp only [value]
  exact card_filter_eval_eq_eval_le ((injective_ofFn χ).ne (injective.comp_left.ne ne)) (degree _) (degree _) _

/-- Among a few candidates, each has a slot to itself. -/
theorem exists_private_slot (I : Finset (BitString χ)) (few : #I * χ < q) (z : BitString χ) :
    ∃ p ∈ slots q z, ∀ z' ∈ I, p ∈ slots q z' → z' = z := by
  let shared := (I.erase z).biUnion fun z' => {a : ZMod q | valueAt z' a = valueAt z a}
  have small : #shared < #(univ : Finset (ZMod q)) :=
    calc _ ≤ #(I.erase z) * χ := card_biUnion_le_card_mul _ _ _ fun z' h => card_agree_le (ne_of_mem_erase h)
      _ ≤ #I * χ := Nat.mul_le_mul_right χ card_erase_le
      _ < _ := by simpa using few
  obtain ⟨a, -, alone⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨_, mem_image_of_mem _ (mem_univ a), fun z' mem h => by_contra fun ne => alone ?_⟩
  obtain ⟨a', -, eq⟩ := mem_image.1 h
  have value : valueAt z' a' = valueAt z a := by simpa using congrArg (Nat.cast (R := ZMod q)) eq
  obtain rfl : a' = a := ZMod.val_injective q (by simpa [value, NeZero.ne q] using eq)
  exact mem_biUnion.2 ⟨z', mem_erase.2 ⟨ne, mem⟩, mem_filter.2 ⟨mem_univ _, value⟩⟩

end AffineExtractors.Election
