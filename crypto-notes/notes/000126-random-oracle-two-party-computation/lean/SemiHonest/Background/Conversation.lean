import SemiHonest.Background.Tables

/-!
# Conversations

The proofs treat Alice and Bob alike, so they use a symmetric description of a protocol. A party's input and tape make up its
*secret*, and both parties draw their secrets from one type `S`. A party is named by a `Bool`: Alice is `false` and Bob is
`true`. In a statement about the party `i`, its secret is `a`, and the secret of the other party, `!i`, is `b`.
-/

noncomputable section
namespace SemiHonest
open Classical Cryptography Finset

/-- The party that sends the message after the first `n`. -/
def speaker (n : ℕ) : Bool := n % 2 = 1

@[simp] theorem speaker_zero : speaker 0 = false := rfl

@[simp] theorem speaker_succ (n : ℕ) : speaker (n + 1) = !speaker n := by
  simp only [speaker]; grind

theorem speaker_eq_false {n : ℕ} : speaker n = false ↔ n % 2 = 0 := by simp [speaker]

/-- The rule by which a party computes its next message from its secret and the messages so far. -/
structure Conversation (Z V S M : Type) where
  next : S → List M → QueryAlg Z V M

namespace Conversation
variable {Z V S M : Type} (C : Conversation Z V S M) (i : Bool) (a b : S) (h : List M) (H : Z → V)

/-- The first `n` messages, when the party `i` has the secret `a` and the other has `b`. -/
def history : ℕ → List M
  | 0 => []
  | n + 1 => history n ++ [(C.next (if speaker n = i then a else b) (history n)).run H]

/-- With the secret `a` and the oracle `H`, the party `i` would have sent its messages in `h`. -/
def Follows : Prop := ∀ n < h.length, speaker n = i → h[n]? = some ((C.next a (h.take n)).run H)

/-- The queries that the party `i` asks in its turns in `h`. -/
def queries : Finset Z :=
  ((range h.length).filter (speaker · = i)).biUnion fun n => ((C.next a (h.take n)).asked H).toFinset

/-- The party's secret, and its queries with their answers. -/
def view : S × Table Z V := (a, .of H (C.queries i a h H))

/-- Whatever messages and answers a party receives, it asks at most `k` distinct queries. -/
def QueriesAtMost (k : ℕ) : Prop := ∀ i a h H, (C.queries i a h H).card ≤ k

@[simp] theorem length_history (n : ℕ) : (C.history i a b H n).length = n := by
  induction n <;> simp [history, *]

theorem history_swap (n : ℕ) : C.history (!i) b a H n = C.history i a b H n := by
  induction n with
  | zero => rfl
  | succ n ih => cases i <;> cases e : speaker n <;> simp_all [history]

theorem take_history {m n : ℕ} (le : m ≤ n) : (C.history i a b H n).take m = C.history i a b H m := by
  induction le with
  | refl => exact List.take_of_length_le (by simp)
  | step le ih => rw [history, List.take_append_of_le_length (by simpa using le), ih]

@[simp] theorem follows_nil : C.Follows i a [] H := by simp [Follows]

theorem follows_snoc (m : M) :
    C.Follows i a (h ++ [m]) H ↔ C.Follows i a h H ∧ (speaker h.length = i → (C.next a h).run H = m) := by
  simp only [Follows, List.length_append, List.length_singleton, Nat.forall_lt_succ_right]
  refine and_congr (forall_congr' fun n => imp_congr_right fun lt => ?_) (by simp [eq_comm])
  rw [List.getElem?_append_left lt, List.take_append_of_le_length lt.le]

theorem mem_queries {z : Z} :
    z ∈ C.queries i a h H ↔ ∃ n < h.length, speaker n = i ∧ z ∈ (C.next a (h.take n)).asked H := by
  simp [queries, and_assoc]

@[simp] theorem queries_nil : C.queries i a [] H = ∅ := by ext; simp [mem_queries]

theorem mem_queries_snoc (m : M) {z : Z} :
    z ∈ C.queries i a (h ++ [m]) H ↔ z ∈ C.queries i a h H ∨ speaker h.length = i ∧ z ∈ (C.next a h).asked H := by
  simp only [mem_queries, List.length_append, List.length_singleton, Nat.exists_lt_succ_right]
  refine or_congr (exists_congr fun n => and_congr_right fun lt => ?_) (by simp)
  rw [List.take_append_of_le_length lt.le]

theorem queries_snoc_of_ne (m : M) (ne : speaker h.length ≠ i) : C.queries i a (h ++ [m]) H = C.queries i a h H := by
  ext; simp [mem_queries_snoc, ne]

theorem queries_subset_append (h' : List M) : C.queries i a h H ⊆ C.queries i a (h ++ h') H := fun z hz => by
  obtain ⟨n, lt, turn, asked⟩ := (C.mem_queries ..).1 hz
  exact (C.mem_queries ..).2 ⟨n, by simp; omega, turn, by rwa [List.take_append_of_le_length lt.le]⟩

/-- **The rectangle property.** The messages are `h` if and only if each party would have sent its own. -/
theorem history_eq_iff : C.history i a b H h.length = h ↔ C.Follows i a h H ∧ C.Follows (!i) b h H := by
  induction h using List.reverseRec with
  | nil => simp [history]
  | append_singleton h m ih =>
    simp only [List.length_append, List.length_singleton, history, List.append_singleton_inj, follows_snoc]
    by_cases e : C.history i a b H h.length = h
    · have := ih.1 e
      cases i <;> cases speaker h.length <;> simp_all
    · have := mt ih.2 e
      tauto

/-! ## A party's behaviour depends only on the answers that it has seen -/

theorem local_queries : Local (C.queries i a h) (C.queries i a h) := fun H H' e => by
  ext z
  simp only [mem_queries]
  refine exists_congr fun n => and_congr_right fun lt => and_congr_right fun turn => ?_
  rw [QueryAlg.asked_congr fun z hz => e z ((C.mem_queries ..).2 ⟨n, lt, turn, hz⟩)]

theorem local_follows : Local (C.queries i a h) (C.Follows i a h) := fun H H' e => by
  refine propext (forall_congr' fun n => imp_congr_right fun lt => imp_congr_right fun turn => ?_)
  rw [QueryAlg.run_congr fun z hz => e z ((C.mem_queries ..).2 ⟨n, lt, turn, hz⟩)]

theorem local_view : Local (C.queries i a h) (C.view i a h) := fun H H' e => by
  simp only [view, C.local_queries i a h H H' e, Prod.mk.injEq, true_and]
  funext z
  by_cases hz : z ∈ C.queries i a h H <;> simp [Table.of, hz, e z]

end Conversation
end SemiHonest
