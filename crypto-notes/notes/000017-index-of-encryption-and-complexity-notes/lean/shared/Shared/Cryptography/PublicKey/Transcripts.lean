import Shared.Cryptography.Definitions.Protocols

/-! # The messages of a protocol -/

noncomputable section
namespace Cryptography.Protocol

variable {A B M K : Type} (P : Protocol A B M K) (a : A) (b : B)

@[simp] theorem history_length (i : ℕ) : (P.history a b i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [history, ih]

theorem history_take {i j : ℕ} (h : i ≤ j) : (P.history a b j).take i = P.history a b i := by
  induction h with
  | refl => exact List.take_of_length_le (by simp)
  | step le ih => rw [history, List.take_append_of_le_length (by simpa using le), ih]

theorem ofFn_view : List.ofFn (P.view a b) = P.transcript a b := by
  have key (n : ℕ) : (List.ofFn fun i : Fin n => P.next a b (P.history a b i)) = P.history a b n := by
    induction n with
    | zero => simp [history]
    | succ n ih => rw [List.ofFn_succ_last]; exact congrArg (· ++ _) ih
  exact key _

/-- All the messages, Alice's key and Bob's key. -/
def outcome : Law ((Fin P.messages → M) × K × K) :=
  P.secretA.bind fun a => P.secretB.map fun b => (P.view a b, P.keyA a (P.transcript a b), P.keyB b (P.transcript a b))

theorem error_eq_outcome : P.error = P.outcome.pr fun r => r.2.1 ≠ r.2.2 := rfl

theorem session_eq_outcome : P.session = P.outcome.map fun r => (r.1, r.2.1) := rfl

end Cryptography.Protocol
