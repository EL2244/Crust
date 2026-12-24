import BraidConjugacy.Definitions
import BraidConjugacy.Braids.Faithful

/-!
# From the presented group to its action

The theorems speak of the group with Artin's presentation, and the proofs of its action on loops. The action is
faithful, so this is only a change of notation.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup hiding map_mul

variable {n : ℕ} {w : Word}

/-- The same word, with its indices as natural numbers. -/
def BraidWord.letters (w : BraidWord n) : Word := w.map fun l => (l.1.val, l.2)

/-- The letters of a word that lie on `n` strands. -/
def BraidWord.ofLetters (n : ℕ) (w : Word) : BraidWord n :=
  w.filterMap fun l => if h : l.1 < n - 1 then some (⟨l.1, h⟩, l.2) else none

@[simp] theorem BraidWord.length_letters (w : BraidWord n) : w.letters.length = w.length := List.length_map _

theorem BraidWord.onStrands (w : BraidWord n) : OnStrands 0 n w.letters :=
  List.forall_mem_map.2 fun l _ => ⟨Nat.zero_le _, Nat.add_lt_of_lt_sub l.1.isLt⟩

theorem OnStrands.letters_ofLetters (h : OnStrands 0 n w) : (BraidWord.ofLetters n w).letters = w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨⟨-, lt⟩, h⟩ := onStrands_cons.1 h
    rw [BraidWord.ofLetters, List.filterMap_cons, dite_eq_left (by omega)]
    exact congrArg (l :: ·) (ih h)

/-- The action of the braid group on loops. -/
def artinAction (n : ℕ) : BraidGroup n →* Braid :=
  BraidGroup.lift (fun i => σ i) (fun i j h => by rw [← h]; exact σ_braid i)
    fun i j h => ((artinRelations_σ _).commute i j h (Nat.lt_succ_self _)).eq

@[simp] theorem artinAction_value (w : BraidWord n) : artinAction n w.value = braid w.letters := by
  rw [BraidWord.value, map_evalWord]
  simp [artinAction, braid, BraidWord.letters, evalWord, Function.comp_def]

/-- Every braid is the value of a word. -/
theorem BraidWord.value_surjective : Function.Surjective (BraidWord.value (n := n)) := fun φ => by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ φ
  obtain ⟨w, rfl⟩ := mk_surjective x
  exact ⟨w, (PresentedGroup.mk_eq_lift (mk w)).symm⟩

/-- **Artin's theorem**: the braid group acts faithfully on the free group. -/
theorem artinAction_injective (n : ℕ) : Function.Injective (artinAction n) := by
  refine (injective_iff_map_eq_one _).2 fun φ h => ?_
  obtain ⟨w, rfl⟩ := BraidWord.value_surjective φ
  have rel : ArtinRelations n fun i => if h : i < n - 1 then BraidGroup.σ ⟨i, h⟩ else (1 : BraidGroup n) := by
    refine ⟨fun i lt => ?_, fun i j h lt => ?_⟩
    · rw [dite_eq_left (show i < n - 1 by omega), dite_eq_left (show i + 1 < n - 1 by omega)]
      exact BraidGroup.braid rfl
    · rw [dite_eq_left (show i < n - 1 by omega), dite_eq_left (show j < n - 1 by omega)]
      exact BraidGroup.commute h
  simpa [BraidWord.value, BraidWord.letters, evalWord, Function.comp_def] using
    rel.evalWord_eq_one w.onStrands (by rwa [← artinAction_value])

theorem isConjugator_iff {φ : BraidWord n} {L : TuplePair n} : IsConjugator φ.value L ↔
    ∀ f ∈ L, braid φ.letters * braid f.1.letters = braid f.2.letters * braid φ.letters := by
  simp only [IsConjugator, mul_inv_eq_iff_eq_mul, ← artinAction_value, ← map_mul, (artinAction_injective n).eq_iff]

end BraidConjugacy
