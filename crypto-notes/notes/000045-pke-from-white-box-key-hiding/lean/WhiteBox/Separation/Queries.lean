import Shared.Complexity.PolyTime
import WhiteBox.Definitions.Obfuscation

/-! # The size of a query, and the time to write it -/

namespace WhiteBox.Query
open Complexity

variable {α : Type}

/-- The size of a query is one more than the total length of its arguments. -/
def size : Query (List α) → ℕ
  | f x => x.length + 1
  | obf C r => C.length + r.length + 1
  | eval h x => h.length + x.length + 1

theorem size_pos (q : Query (List α)) : 0 < q.size := by cases q <;> exact Nat.succ_pos _

theorem size_le_codeLength [Coded α] (q : Query (List α)) : q.size ≤ codeLength q := by
  rw [codeLength_eq]
  rcases q with x | ⟨x, y⟩ | ⟨x, y⟩
  · exact (length_lt_size_enc x).trans_le (Tree.size_snd_le (enc (Query.f x)))
  all_goals
    refine le_trans ?_ ((Tree.size_snd_le _).trans (Tree.size_snd_le _))
    exact Nat.succ_le_succ (Nat.add_le_add (length_lt_size_enc x).le (length_lt_size_enc y).le)

theorem finite_size_le (n : ℕ) : {q : Query BitString | q.size ≤ n}.Finite := by
  have strings := List.finite_length_le Bool n
  refine ((strings.image f).union ((strings.image2 obf strings).union (strings.image2 eval strings))).subset ?_
  rintro (_ | _ | _) small <;> simp [size] at small ⊢ <;> omega

variable {e : α → Tree} {X : Type} [Coded X] {x y : α → X}

@[ptime] theorem ptime_f (hx : PTime e x) : PTime e fun a => Query.f (x a) := hx.inl (γ := fun _ => X × X ⊕ X × X)

@[ptime] theorem ptime_obf (hx : PTime e x) (hy : PTime e y) : PTime e fun a => Query.obf (x a) (y a) :=
  ((hx.pair hy).inl (γ := fun _ => X × X)).inr (β := fun _ => X)

@[ptime] theorem ptime_eval (hx : PTime e x) (hy : PTime e y) : PTime e fun a => Query.eval (x a) (y a) :=
  ((hx.pair hy).inr (β := fun _ => X × X)).inr (β := fun _ => X)

end WhiteBox.Query
