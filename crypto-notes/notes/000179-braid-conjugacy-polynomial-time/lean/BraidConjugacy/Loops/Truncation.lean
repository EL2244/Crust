import BraidConjugacy.Loops.Tree

/-!
# Comparing loops by their first letters

The order of two loops is decided where their words first differ. So cutting all words off after `m` letters preserves
the order, except that it can make different loops equal.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {x y : F} {u v : Word} {m p : ℕ}

theorem headSide_take_succ (w : Word) (m : ℕ) : headSide (w.take (m + 1)) = headSide w := by cases w <;> rfl

theorem wordBefore_take_iff (h : u.take m ≠ v.take m) : WordBefore p (u.take m) (v.take m) ↔ WordBefore p u v := by
  induction m generalizing p u v with
  | zero => simp at h
  | succ m ih =>
    rcases u with _ | ⟨l, u⟩
    · simp only [List.take_nil, WordBefore, headSide_take_succ]
    · by_cases e : side l = headSide v
      · obtain ⟨v, rfl⟩ := headSide_eq_side.1 e.symm
        simpa only [List.take_succ_cons, WordBefore.cons_iff] using ih (by simpa using h)
      · simp only [List.take_succ_cons, WordBefore, headSide_take_succ, e, false_and]

theorem toWord_mk_take (x : F) (m : ℕ) : (mk (x.toWord.take m) : F).toWord = x.toWord.take m :=
  (toWord_of_eq_append (List.take_append_drop m _).symm).1

theorem take_lt_take_iff (h : x.toWord.take m ≠ y.toWord.take m) :
    (mk (x.toWord.take m) : F) < mk (y.toWord.take m) ↔ x < y := by
  rw [lt_iff_wordBefore, toWord_mk_take, toWord_mk_take, wordBefore_take_iff h, lt_iff_wordBefore]

theorem monotone_take (m : ℕ) : Monotone fun x : F => (mk (x.toWord.take m) : F) := fun _ _ h =>
  not_lt.1 fun lt => h.not_gt ((take_lt_take_iff fun e => lt.ne (congrArg mk e)).1 lt)

end BraidConjugacy
