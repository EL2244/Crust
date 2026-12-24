import SecretSBoxes.Mac.Candidates
import SecretSBoxes.Requirements

/-!
# Labels from the lone lookup (Section 2.4)

The hidden bits are those of the differences `S e + S 0`. Consider a guess `b` at bit `j` of one of them. To make one bit of
its string, toss a secret coin. On heads take a sample that starts with `0`, and output bit `j` of its second word. On tails
take one that starts with `e`, and add `b` to that bit. If the guess is right, both give bit `j` of `S 0 + Q u`, which the
hidden bits determine. If it is wrong, the coin is added to that bit and makes it uniform.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Mac
open Complexity Cryptography
variable {n w m : ℕ}

/-- A hidden bit is named by a word `e` and a position `j`. -/
abbrev BitName (w : ℕ) : Type := Word w × Fin w

/-- One sample is used for each hidden bit, each guess at it, and each of the `m` bits of its string. -/
abbrev Slot (w m : ℕ) : Type := BitName w × F2 × Fin m

/-- The public parameter has the `u` of each of these samples, and the word `S 0`. -/
abbrev Parameter (n w m : ℕ) : Type := (Slot w m → Message (n + 1) w) × Word w

/-- The hidden bits. -/
def differences (S : SBox w) (q : BitName w) : F2 := S q.1 q.2 + S 0 q.2

/-- The inverse of the S-box that has the first entry `d` and the differences `V`. -/
def inverseFrom (d : Word w) (V : BitName w → F2) : Table w := tabulate fun y e => (fun t => V (e, t)) + d = y

theorem inverseFrom_differences (S : SBox w) : inverseFrom (S 0) (differences S) = S.symm := by
  have entry (e : Word w) : (fun t => differences S (e, t)) + S 0 = S e := add_add_cancel_right (S e) (S 0)
  exact tabulate_eq fun y e => by rw [entry, Equiv.symm_apply_eq, eq_comm]

/-- The labels: the bits of `S 0 + Q u` in the slots of the right guesses. -/
def labels (p : Parameter n w m × (BitName w → F2)) (q : BitName w) : Str m :=
  fun i => p.1.2 q.2 + tag (inverseFrom p.1.2 p.2) (p.1.1 (q, p.2 q, i)) q.2

/-- The coin of a slot chooses the first word of its sample. -/
def firstWord (coins : Slot w m → F2) (h : Slot w m) : Word w := if coins h = 1 then h.1.1 else 0

/-- The published strings, made from the coins and the second words of the samples. -/
def strings (coins : Slot w m → F2) (second : Slot w m → Word w) (q : BitName w) (guess : F2) : Str m :=
  fun i => second (q, guess, i) q.2 + guess * coins (q, guess, i)

/-- The coin shows only if the guess is wrong. -/
theorem strings_apply (S : SBox w) (u : Slot w m → Message (n + 1) w) (coins : Slot w m → F2) (q guess i) :
    strings coins (fun h => secondWord S (firstWord coins h, u h)) q guess i =
      S 0 q.2 + tag S.symm (u (q, guess, i)) q.2 + if guess = differences S q then 0 else coins (q, guess, i) := by
  have tails : ∀ entry first chain guess : F2,
      entry + chain + guess = first + chain + if guess = entry + first then 0 else 1 := by decide
  rcases F2.eq_zero_or_one (coins (q, guess, i)) with coin | coin
  · simp [strings, secondWord, firstWord, coin]
  · simpa [strings, secondWord, firstWord, differences, coin] using tails _ _ _ _

/-- So the right guesses get their labels, and the wrong ones get uniform strings. -/
theorem strings_are_planted (S : SBox w) (u : Slot w m → Message (n + 1) w) :
    (law fun coins : Slot w m → F2 => strings coins fun h => secondWord S (firstWord coins h, u h)) =
      law (plant (differences S) (labels ((u, S 0), differences S))) := by
  let wrong (q : BitName w) (i : Fin m) : Slot w m := (q, differences S q + 1, i)
  let shift (q : BitName w) : Str m := fun i => S 0 q.2 + tag S.symm (u (wrong q i)) q.2
  have uniform : (law fun (coins : Slot w m → F2) q i => coins (wrong q i)) = unif (BitName w → Str m) :=
    law_of_surjective (AddMonoidHom.mk' (fun (coins : Slot w m → F2) q i => coins (wrong q i)) fun _ _ => rfl)
      fun noise => ⟨fun h => noise h.1 h.2.2, rfl⟩
  rw [← law_comp (law_add_left shift) (plant _ _), ← law_comp uniform]
  refine law_congr fun coins => ?_
  funext q guess i
  rw [strings_apply, plant]
  split_ifs with right
  · simp only [labels, inverseFrom_differences, right, add_zero]
  · obtain rfl : guess = differences S q + 1 := (F2.add_one_eq_of_ne right).symm
    rfl

/-! ## The cost of the labels

The exponent must not depend on the length of the messages, because that length is chosen afterwards. -/

theorem labels_circuit : ∃ s : ℕ → ℕ,
    (∀ w n m, n < w → HasCirc (labels (n := n) (w := w) (m := m)) (m * s w)) ∧ PolyInN s := by
  obtain ⟨a, invert, _⟩ : ∃ a : ℕ → ℕ,
      (∀ w, HasCirc (fun p : Word w × (BitName w → F2) => inverseFrom p.1 p.2) (a w)) ∧ PolyInN a := by
    have entry w (e y : Word w) := Decides.eq ((wires fun (p : Word w × (BitName w → F2)) (t : Fin w) => p.2 (e, t)).add
      (wires fun p : Word w × (BitName w → F2) => p.1)) (wires fun _ => y)
    exact ⟨_, fun w => tabulate_circuit fun y e => entry w e y, by poly_in_N⟩
  obtain ⟨b, chain, _⟩ := tag_circuit
  refine ⟨fun w => N w * w * (2 * (w * b w + a w + 4)), fun w n m short => ?_, by poly_in_N⟩
  have bit (j : Fin w) (h : Slot w m) : HasCirc (fun p : Parameter n w m × (BitName w → F2) =>
      p.1.2 j + tag (inverseFrom p.1.2 p.2) (p.1.1 h) j) (w * b w + a w + 1) := by
    have inverse := (invert w).comp (wires fun p : Parameter n w m × (BitName w → F2) => (p.1.2, p.2))
    have value := ((chain (n + 1) w).mono (Nat.mul_le_mul_right _ short)).comp (inverse.prodMk (wires fun p => p.1.1 h))
    exact (HasCirc.op (· + ·) (wires fun p : Parameter n w m × (BitName w → F2) => p.1.2 j)
      ((IsProj.apply j).comp_circ value)).mono (by omega)
  have chosen (q : BitName w) (i : Fin m) :=
    HasCirc.cases (wires fun p : Parameter n w m × (BitName w → F2) => p.2 q) fun guess => bit q.2 (q, guess, i)
  refine (HasCirc.pi_const fun q => HasCirc.pi_const (chosen q)).mono (le_of_eq ?_)
  simp only [Fintype.card_prod, ↓card_word, Fintype.card_fin, len_F2, ZMod.card]
  ring

end SecretSBoxes.Mac
