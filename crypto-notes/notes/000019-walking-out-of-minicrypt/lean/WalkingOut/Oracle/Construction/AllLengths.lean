import WalkingOut.Oracle.Construction.Gates
import WalkingOut.Oracle.Tools.AlmostSurely

/-!
# One oracle for all lengths (Section 10.3)

The oracle has an independent random forest for every length, and one more function `H` that does Eve's computation for
her.
-/

noncomputable section
namespace WalkingOut.Oracle
open Complexity Cryptography Function Shape

/-- The first bit of a query chooses between the forests `b` and the helper function `H`. -/
def withHelper (b H : BitList → F2) : BitList → F2
  | [] => 0
  | e :: u => if e = 1 then b u else H u

/-- The values of `H` on strings of at most `n` bits. -/
def trunc (n : ℕ) (H : BitList → F2) : BitList → F2 := fun u => if u.length ≤ n then H u else 0

/-- A shape for each length. -/
structure Forests : Type where
  shape : ℕ → Shape
  long : ∀ ℓ, ℓ ≤ (shape ℓ).w

namespace Forests
variable (F : Forests) {ℓ : ℕ}

/-- A configuration for each length. -/
abbrev Config : Type := ∀ ℓ, (F.shape ℓ).forest.Config

/-- The paper's distribution `P`: the configurations are uniform and independent. -/
abbrev measure : MeasureTheory.Measure F.Config := uniformProduct fun ℓ => (F.shape ℓ).forest.Config

/-- A query to the forests names a length and a gate. It is padded to be longer than the strings of that forest, so that
a small circuit reaches only small forests. -/
def word (g : (F.shape ℓ).Gate) : BitList := unary ℓ ++ unary (F.shape ℓ).s ++ g.word

/-- The elementary gates of all the forests, as one function on strings. Whatever follows the word of a gate is ignored,
and a string that does not begin with one has the answer 0. -/
def elementary (x : F.Config) : BitList → F2 :=
  extend (fun q : (Σ ℓ, (F.shape ℓ).Gate) × BitList => F.word q.1.2 ++ q.2) (fun q => q.1.2.value (x q.1.1)) 0

/-- The forests together with the helper function. -/
def onStrings (x : F.Config) (H : BitList → F2) : BitList → F2 := withHelper (F.elementary x) H

/-- **The oracle.** -/
abbrev oracle (x : F.Config) (H : BitList → F2) : Oracle := onWords (F.onStrings x H)

theorem elementary_word_append (x : F.Config) (g : (F.shape ℓ).Gate) (u : BitList) :
    F.elementary x (F.word g ++ u) = g.value (x ℓ) := by
  refine FactorsThrough.extend_apply (f := fun q : (Σ ℓ, (F.shape ℓ).Gate) × BitList => F.word q.1.2 ++ q.2)
    (g := fun q => q.1.2.value (x q.1.1)) ?_ 0 (⟨ℓ, g⟩, u)
  rintro ⟨⟨ℓ, g⟩, u⟩ ⟨⟨ℓ', g'⟩, u'⟩ same
  simp only [word, List.append_assoc, unary_append_inj] at same
  obtain ⟨rfl, -, same⟩ := same
  rw [Gate.eq_of_word_append same]

/-- A string of at most `n` bits has the answer 0, or that of a gate of at most `n` bits in a forest whose strings
have at most `n` bits. -/
theorem elementary_cases {u : BitList} {n : ℕ} (short : u.length ≤ n) : (∀ x, F.elementary x u = 0) ∨
    ∃ (ℓ : ℕ) (g : (F.shape ℓ).Gate), (F.shape ℓ).s ≤ n ∧ g.word.length ≤ n ∧
      ∀ x, F.elementary x u = g.value (x ℓ) := by
  by_cases begins : ∃ q : (Σ ℓ, (F.shape ℓ).Gate) × BitList, F.word q.1.2 ++ q.2 = u
  · obtain ⟨⟨⟨ℓ, g⟩, rest⟩, rfl⟩ := begins
    simp only [word, List.length_append, length_unary] at short
    exact .inr ⟨ℓ, g, by omega, by omega, fun x => F.elementary_word_append x g rest⟩
  · exact .inl fun _ => extend_apply' _ _ _ begins

theorem length_word_le (g : (F.shape ℓ).Gate) : (F.word g).length ≤ 6 * (F.shape ℓ).w + g.word.length := by
  have := F.long ℓ
  have := (F.shape ℓ).le_w
  simp only [word, List.length_append, length_unary, s_eq]
  omega

theorem length_childBit_le (c : (F.shape ℓ).forest.Cell) (i : Fin (F.shape ℓ).s) :
    (F.word (.childBit c i)).length ≤ 4 * (F.shape ℓ).s := by
  linarith [F.length_word_le (.childBit c i), Gate.length_childBit_le c i, (F.shape ℓ).s_eq, (F.shape ℓ).w.zero_le]

theorem length_heightLe_le (h : (F.shape ℓ).forest.Label) (t : ℕ) :
    (F.word (.heightLe h t)).length ≤ 3 * (F.shape ℓ).s + 2 ^ t := by
  linarith [F.length_word_le (.heightLe h t), Gate.length_heightLe_le h t, (F.shape ℓ).s_eq, (F.shape ℓ).w.zero_le]

end Forests
end WalkingOut.Oracle
