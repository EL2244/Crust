import PerfectCorrectness.KeyAgreement.Runs

/-! # An empty message, which makes the listener the last speaker -/

noncomputable section
namespace PerfectCorrectness.KeyAgreement
open Complexity Cryptography

section
variable {A B M K : Type} [Zero M] (P : Protocol A B M K)

/-- After `P` the listener sends zero. The keys stay as they were. -/
@[reducible] def extraTurn : Protocol A B M K where
  secretA := P.secretA
  secretB := P.secretB
  messages := P.messages + 1
  sayA a t := if t.length < P.messages then P.sayA a t else 0
  sayB b t := if t.length < P.messages then P.sayB b t else 0
  keyA a t := P.keyA a (t.take P.messages)
  keyB b t := P.keyB b (t.take P.messages)

theorem runs_extraTurn : runs (extraTurn P) = (runs P).map fun r => (Fin.snoc r.1 0, r.2.2, r.2.1) := by
  have next (a b t) : (extraTurn P).next a b t = if t.length < P.messages then P.next a b t else 0 := by
    simp only [Protocol.next]
    split_ifs <;> rfl
  have history (a b) (i : ℕ) (hi : i ≤ P.messages) : (extraTurn P).history a b i = P.history a b i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Protocol.history, ih (by omega), next, ite_eq_left (by rwa [Protocol.history_length]), Protocol.history]
  have old (a b) : ((extraTurn P).transcript a b).take P.messages = P.transcript a b :=
    (Protocol.history_take _ a b (Nat.le_succ _)).trans (history a b _ le_rfl)
  have view (a b) : (extraTurn P).view a b = Fin.snoc (P.view a b) 0 := funext fun i => by
    rw [Protocol.view, history a b i (Nat.le_of_lt_succ i.2), next]
    induction i using Fin.lastCases <;> simp [Protocol.view]
  have turn : (P.messages + 1) % 2 = 1 ↔ ¬P.messages % 2 = 1 := by omega
  simp only [runs, speakerKey, listenerKey, view, old, turn, ite_not]
  rfl

end

theorem isEfficient_extraTurn {A B M K : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (M n)]
    [∀ n, Coded (K n)] [∀ n, Zero (M n)] {P : ∀ n, Protocol (A n) (B n) (M n) (K n)} (h : Protocol.IsEfficient P)
    (zero : PTime enc fun n => (0 : M n)) : Protocol.IsEfficient fun n => extraTurn (P n) := by
  have messages := h.messages.ptime
  refine ⟨h.secretA, h.secretB, ?_, h.short, ?_, ?_, ?_, ?_⟩ <;>
    efficient [h.sayA.call₂, h.sayB.call₂, h.keyA.call₂, h.keyB.call₂]

end PerfectCorrectness.KeyAgreement
