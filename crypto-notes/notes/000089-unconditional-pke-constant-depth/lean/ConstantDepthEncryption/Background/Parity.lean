import ConstantDepthEncryption.Background.Formulas

/-!
# The parity of polylogarithmically many bits

A lookup table of polynomial size computes the parity of logarithmically many bits. A tree of such tables, of height `h`, handles
the `h`-th power of that number.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset

variable {X : Type} [Bits X] {w d ν h : ℕ}

/-- **Lemma 5.1 (b).** If there is room for tables on `ν` bits, the parity of at most `ν ^ h` bits takes `2 h` further layers. -/
theorem ShallowMap.sum {ι : Type} {S : Finset ι} {f : ι → X → F2} (table : 2 ^ ν ≤ w) (few : #S ≤ ν ^ h)
    (hf : ∀ i ∈ S, ShallowMap w d (f i)) : ShallowMap w (d + 2 * h) fun x => ∑ i ∈ S, f i x := by
  induction h generalizing ι with
  | zero =>
    obtain rfl | ⟨i, rfl⟩ := (Nat.le_one_iff_eq_zero_or_eq_one.1 few).imp card_eq_zero.1 card_eq_one.1
    · exact ShallowMap.wiring (.const 0)
    · simpa using hf
  | succ h ih =>
    -- Divide the bits into `ν` groups, and look up the parity of the groups' parities.
    obtain ⟨place⟩ : Nonempty (S ↪ Fin ν × Fin (ν ^ h)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [pow_succ'] using few)
    have small (j : Fin ν) : #{i | (place i).1 = j} ≤ ν ^ h :=
      (card_le_card_of_injOn (t := univ) (fun i => (place i).2) (fun _ _ => mem_univ _) fun i hi i' hi' eq =>
        place.injective (Prod.ext ((mem_filter.1 hi).2.trans (mem_filter.1 hi').2.symm) eq)).trans (by simp)
    have groups : ShallowMap w (d + 2 * h) fun x j => ∑ i with (place i).1 = j, f i x :=
      .pi fun j => ih (small j) fun i _ => hf i i.2
    refine shallowMap_F2.2 (groups.lookup (by simpa using table) (by simpa using Nat.lt_two_pow_self.le.trans table) ?_)
    intro x x' same
    simp only [← sum_coe_sort S, ← sum_fiberwise univ fun i : S => (place i).1, same]

end ConstantDepthEncryption
