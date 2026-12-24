import ThreeXors.Definitions

/-! # CBC-MAC over a large secret S-box

The key is a permutation S of the N = 2^w words, given as a table. A message has a constant number r of words, and
sizes are measured in terms of N. -/

namespace BlockCiphers.LargeSBoxes
open ThreeXors

abbrev Word (w : Nat) : Type := Bits (Fin w)

def IsPermutation {w : Nat} (S : Word w → Word w) : Prop := ∀ a b, S a = S b → a = b

/-- The tag S(x_r ⊕ S(⋯ ⊕ S(x₂ ⊕ S(x₁)) ⋯)) of a message x. -/
def cbcTag {w r : Nat} (S : Word w → Word w) (x : Fin r → Word w) : Word w :=
  Fin.foldl r (fun state i => S fun t => state t + x i t) fun _ => 0

/-- Given N^ρ uniform messages with their tags, it is hard to find a permutation with the same tags: for all large w,
each circuit of an allowed size succeeds with probability below 1/2 for some key. `allowed w j` says that size 2^j is
allowed at word length w. -/
def KeyRecoveryIsHard (r ρ : Nat) (allowed : Nat → Nat → Prop) : Prop := ∃ w₀, ∀ w ≥ w₀, ∀ j, allowed w j →
  ∀ A : Bits (Fin (2 ^ (ρ * w)) × Option (Fin r) × Fin w) → Bits (Word w × Fin w), HasCircuit A (2 ^ j) →
    ∃ S, IsPermutation S ∧ prob (tuples (tuples (bits w) r) (2 ^ (ρ * w))) (fun x =>
      let guess : Word w → Word w := fun a t => A (fun (i, place, t) => place.elim (cbcTag S (x i)) (x i) t) (a, t)
      IsPermutation guess ∧ ∀ i, cbcTag guess (x i) = cbcTag S (x i)) < 1 / 2

end BlockCiphers.LargeSBoxes
