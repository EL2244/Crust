import WalkingOut.Definitions.Conversation

/-!
# The transcript of a conversation

A transcript is defined by recursion on the rounds. To identify it, it is enough to name the requests and check that
each is Bob's reaction to the answer before.
-/

namespace WalkingOut.Conversation
variable {r : ℕ} {A B I Q R : Type} (C : Conversation r A B I Q R) (a : Bool × A) (b : B)

/-- After round `t`, the last answer is the one in the transcript. -/
theorem lastAnswer_succ (t : Fin r) : C.lastAnswer a b (t.val + 1) = some ((C.play a b).view.2 t).2 :=
  dite_eq_left t.isLt

/-- Requests that are consistent with both parties' coins are the requests of the run. -/
theorem view_eq (y : Fin r → Q) (first : ∀ t : Fin r, t.val = 0 → C.request t (b, none) = y t)
    (later : ∀ t : Fin r, t.val ≠ 0 →
      C.request t (b, some (C.answer (before t) (a, C.opening b, y (before t)))) = y t) :
    (C.play a b).view = (C.opening b, fun t => (y t, C.answer t (a, C.opening b, y t))) := by
  have requests (t : ℕ) (h : t < r) : C.request ⟨t, h⟩ (b, C.lastAnswer a b t) = y ⟨t, h⟩ := by
    induction t with
    | zero => exact first _ rfl
    | succ t ih =>
      rw [lastAnswer, dite_eq_left (Nat.lt_of_succ_lt h), ih]
      exact later ⟨t + 1, h⟩ t.succ_ne_zero
  exact congrArg (C.opening b, ·) (funext fun t =>
    congrArg (fun y => (y, C.answer t (a, C.opening b, y))) (requests t t.isLt))

/-- Bob forms his guess from the answer of the last round. -/
theorem guess_eq (t : Fin r) (last : t.val + 1 = r) :
    (C.play a b).bob = C.guess (b, some ((C.play a b).view.2 t).2) := by
  rw [← lastAnswer_succ, last]
  rfl

end WalkingOut.Conversation
