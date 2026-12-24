import ArbitraryGates.Definitions
import Superlinear.Gates.Numbers

/-! # The stable sort of a block

A stable sort is a sort by distinct numbers: the key of each word, followed by its index. So any method of sorting will
do, be it a sorting network or counting. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Superlinear
variable {W k : ℕ} {ω : Type} {key : Fin W → Word k} {σ : Equiv.Perm (Fin W)}

/-- There is only one way to sort distinct numbers. -/
theorem sort_eq_of_strictMono {f : Fin W → ℕ} (increasing : StrictMono (f ∘ σ)) : Tuple.sort f = σ :=
  (Tuple.eq_sort_iff.2 ⟨increasing.monotone, fun _ _ lt same => absurd same (increasing lt).ne⟩).symm

theorem sortBlock_eq_of_strictMono (increasing : StrictMono fun p => num (key (σ p))) (word : Fin W → ω) :
    sortBlock key word = fun p => word (σ p) := by
  unfold sortBlock
  rw [sort_eq_of_strictMono (f := num ∘ key) increasing]

/-- The key of a word followed by its index, as one number. -/
def stableKey (key : Fin W → Word k) (i : Fin W) : ℕ := num (key i) * W + i

theorem stableKey_lt_iff {i j : Fin W} :
    stableKey key i < stableKey key j ↔ num (key i) < num (key j) ∨ key i = key j ∧ i < j := by
  have next {a b : ℕ} (lt : a < b) : a * W + W ≤ b * W := (Nat.succ_mul a W).ge.trans (Nat.mul_le_mul_right W lt)
  rw [stableKey, stableKey, ← num_injective.eq_iff]
  rcases lt_trichotomy (num (key i)) (num (key j)) with lt | same | gt
  · have := next lt; omega
  · rw [same]; omega
  · have := next gt; omega

theorem stableKey_injective (key : Fin W → Word k) : Function.Injective (stableKey key) := fun i j same =>
  Fin.ext (by simpa only [stableKey, Nat.mul_add_mod_of_lt i.2, Nat.mul_add_mod_of_lt j.2] using congrArg (· % W) same)

/-- The stable sort puts these numbers in increasing order. -/
theorem strictMono_stableKey (key : Fin W → Word k) : StrictMono fun p => stableKey key (Tuple.sort (num ∘ key) p) :=
  have ⟨sorted, stable⟩ := (Tuple.eq_sort_iff (f := num ∘ key)).1 rfl
  fun p q lt => stableKey_lt_iff.2 <|
    (sorted lt.le).lt_or_eq.imp_right fun same => ⟨num_injective same, stable p q lt same⟩

/-- Conversely, whatever sorts these numbers is the stable sort. -/
theorem sortBlock_eq_of_stableKey (sorted : Monotone fun p => stableKey key (σ p)) (word : Fin W → ω) :
    sortBlock key word = fun p => word (σ p) :=
  funext fun p => congrArg word <| stableKey_injective key <|
    congrFun (Tuple.unique_monotone (f := stableKey key) (strictMono_stableKey key).monotone sorted) p

/-- The word that comes to the place `p` is the one with `p` words in front of it. -/
theorem card_earlier_eq_iff (key : Fin W → Word k) (i p : Fin W) :
    #{j | stableKey key j < stableKey key i} = p ↔ i = sortBlock key id p := by
  obtain ⟨q, rfl⟩ := (Tuple.sort (num ∘ key)).surjective i
  have earlier : #(Iio q) = #{j | stableKey key j < stableKey key (Tuple.sort (num ∘ key) q)} :=
    card_equiv (Tuple.sort (num ∘ key)) fun r => by simpa using (strictMono_stableKey key).lt_iff_lt.symm
  rw [← earlier, Fin.card_Iio, Fin.val_inj]
  exact (Equiv.injective _).eq_iff.symm

end ArbitraryGates
