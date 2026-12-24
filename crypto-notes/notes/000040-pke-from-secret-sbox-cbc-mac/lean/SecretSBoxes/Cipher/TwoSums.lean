import SecretSBoxes.Circuits
import Shared.Probability.Part

/-!
# Functions of two sums

Solved for one word of the ciphertext, equation (4.1) is a secret function that depends on its input only through two sums
of lookups. These functions take the place of the paper's sample systems (Definition 9.3).

Change two words of one sum. If the two changes cancel, the value stays the same, whatever the other words are. Otherwise it
changes, since all the tables are permutations. The list of the changes that cancel is the secret that we will hide.
-/

noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Function

/-- An input: the first word of each of the two sums, and the other words. `side j` will say which sum reads word `j`. -/
abbrev Point (J : Type) (w : ℕ) : Type := (Bool → Word w) × (J → Word w)

variable {J : Type} {w : ℕ}

/-! ## Changing two words of one sum -/

section
variable (side : J → Bool) (j : J)

/-- The first word of the sum that reads word `j`, and word `j` itself. -/
def twoWords (p : Point J w) : Word w × Word w := (p.1 (side j), p.2 j)

variable [DecidableEq J]

/-- Replace these two words by `e`. -/
def write (e : Word w × Word w) (p : Point J w) : Point J w := (update p.1 (side j) e.1, update p.2 j e.2)

@[simp] theorem twoWords_write (e : Word w × Word w) (p : Point J w) : twoWords side j (write side j e p) = e := by
  simp [twoWords, write]

@[simp] theorem write_write (e e' : Word w × Word w) (p : Point J w) :
    write side j e (write side j e' p) = write side j e p := by simp [write]

@[simp] theorem write_twoWords (p : Point J w) : write side j (twoWords side j p) p = p := by simp [twoWords, write]

theorem write_isProj [Finite J] (e : Word w × Word w) : IsProj (write side j e) :=
  .prodMk (.update _ IsProj.id.fst (.const _)) (.update _ IsProj.id.snd (.const _))

theorem twoWords_isPart : IsPart (twoWords (w := w) side j) fun p e => write side j e p := by constructor <;> simp

end

/-! ## The functions -/

/-- A permutation for each word, and a function of the two sums that notices any change in just one of them. -/
structure TwoSums (side : J → Bool) (w : ℕ) where
  first : Bool → SBox w
  other : J → SBox w
  outer : (Bool → Word w) → Word w
  sensitive : ∀ z z' s, z (!s) = z' (!s) → outer z = outer z' → z s = z' s

namespace TwoSums
variable {side : J → Bool} (F : TwoSums side w)

/-- What the two words `e` add to their sum. -/
def part (j : J) (e : Word w × Word w) : Word w := F.first (side j) e.1 + F.other j e.2

/-- If the second of the two words `e` is changed to zero, this is the first word that cancels the change. -/
def cancelling (j : J) (e : Word w × Word w) : Word w := (F.first (side j)).symm (F.part j e - F.other j 0)

variable [Fintype J]

/-- The two sums. -/
def sums (p : Point J w) (s : Bool) : Word w := F.first s (p.1 s) + ∑ j, if side j = s then F.other j (p.2 j) else 0

/-- The value of the function. -/
def eval (p : Point J w) : Word w := F.outer (F.sums p)

variable [DecidableEq J]

theorem sums_write (j : J) (e : Word w × Word w) (p : Point J w) (s : Bool) :
    F.sums (write side j e p) s = F.sums p s + if side j = s then F.part j e - F.part j (twoWords side j p) else 0 := by
  have term (i : J) : (if side i = s then F.other i (update p.2 j e.2 i) else 0) =
      (if side i = s then F.other i (p.2 i) else 0) +
        if i = j then (if side j = s then F.other j e.2 - F.other j (p.2 j) else 0) else 0 := by
    by_cases same : i = j
    · by_cases own : side j = s <;> simp [same, own]
    · simp [same]
  simp only [sums, write, term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases own : side j = s
  · subst own
    simp only [update_self, ite_true, part, twoWords]
    abel
  · simp [own, Ne.symm own]

/-- **Exactly one first word keeps the value the same,** and it does not depend on the rest of the point. -/
theorem eval_write_eq_iff (j : J) (e : Word w × Word w) (v : Word w) (p : Point J w) :
    F.eval (write side j (v, 0) p) = F.eval (write side j e p) ↔ v = F.cancelling j e := by
  have cancels : v = F.cancelling j e ↔ F.part j (v, 0) = F.part j e := by
    rw [cancelling, Equiv.eq_symm_apply, eq_sub_iff_add_eq]
    rfl
  refine Iff.trans ⟨fun same => ?_, fun same => congrArg F.outer (funext fun s => ?_)⟩ cancels.symm
  · have equal := F.sensitive _ _ (side j) (by simp [sums_write]) same
    rwa [sums_write, sums_write, ite_eq_left rfl, ite_eq_left rfl, add_right_inj, sub_left_inj] at equal
  · rw [sums_write, sums_write, same]

end TwoSums
end SecretSBoxes.Cipher
