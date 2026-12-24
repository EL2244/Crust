import Garbling.Common.Randomized
import Garbling.Common.Tables

/-!
# Conversations

The normal form of a protocol (end of Section 5.2). There are exactly `n` rounds. The parties have memory, keep within
their budgets on all answers and all messages, and make no queries after the last round.
-/

noncomputable section
namespace Garbling
open Cryptography Classical

inductive Party
  | alice
  | bob
  deriving DecidableEq, Inhabited

instance : Fintype Party := ⟨{.alice, .bob}, fun p => by cases p <;> simp⟩

def Party.other : Party → Party
  | alice => bob
  | bob => alice

/-- The party who speaks after `i` messages. -/
def sender (i : ℕ) : Party := if i % 2 = 0 then .alice else .bob

/-- On every sequence of answers, the algorithm pays for its queries out of the budget `b`, and if its output is `a`
then it has at least `left a` left. -/
def Spends {α : Type} (left : α → ℕ) : QueryAlg Query Answer α → ℕ → Prop
  | .ret a, b => left a ≤ b
  | .ask q k, b => q.length ≤ b ∧ ∀ r, Spends left (k r) (b - q.length)

/-- A conversation of `n` rounds in which each party has a budget of at most `n`. -/
structure Conversation (n : ℕ) where
  (Mem Msg Key : Type)
  [msgs : Inhabited Msg]
  [keys : Inhabited Key]
  start : Party → Law Mem
  /-- From its memory and the messages so far, the sender computes its message and its new memory. -/
  speak : Mem → List Msg → QueryAlg Query Answer (Msg × Mem)
  key : Mem → Key
  budget : Mem → ℕ
  budget_le : ∀ m, budget m ≤ n
  spends : ∀ m msgs, Spends (fun out => budget out.2) (speak m msgs) (budget m)

attribute [instance] Conversation.msgs Conversation.keys

namespace Conversation
variable {n : ℕ} (C : Conversation n)

/-- The transcript, Alice's key and Bob's key. -/
abbrev Outcome : Type := List C.Msg × C.Key × C.Key

/-- `k` more rounds, after the messages `msgs` and with the memories `m`. -/
def rest : ℕ → List C.Msg → (Party → C.Mem) → QueryAlg Query Answer C.Outcome
  | 0, msgs, m => .ret (msgs, C.key (m .alice), C.key (m .bob))
  | k + 1, msgs, m => (C.speak (m (sender msgs.length)) msgs).bind fun out =>
      rest k (msgs ++ [out.1]) (Function.update m (sender msgs.length) out.2)

/-- The law of the outcome when the oracle is `O`. -/
def outcome (O : Query → Answer) : Law C.Outcome := (Law.pi C.start).map fun m => (C.rest n [] m).run O

/-- An eavesdropper of the given cost breaks the conversation with loss `δ`, on a table that is random as far as anyone
can afford to read it. -/
def Broken (mode : Mode) (F : Format) (cost : ℕ) (δ : ℝ) : Prop :=
  ∃ L, n ≤ L ∧ cost ≤ L ∧ ∃ E : List C.Msg → RandAlg EveQuery Answer C.Key,
    (∀ tr, (E tr).CostsAtMost EveQuery.length cost) ∧
    Close δ ((tableOn mode (queriesUpTo L)).bind fun H => C.outcome (oracle F H))
      ((tableOn mode (queriesUpTo L)).bind fun H => (C.outcome (oracle F H)).bind fun o =>
        ((E o.1).run (eveOracle F H)).map fun k => (o.1, k, o.2.2))

end Conversation

/-! ## Rules -/

@[simp] theorem Party.other_other (p : Party) : p.other.other = p := by cases p <;> rfl
@[simp] theorem Party.other_ne (p : Party) : p.other ≠ p := by cases p <;> simp [other]
@[simp] theorem Party.ne_other (p : Party) : p ≠ p.other := p.other_ne.symm
theorem Party.eq_or_other (p p' : Party) : p' = p ∨ p' = p.other := by cases p <;> cases p' <;> simp [other]

theorem Party.sum_eq {M : Type} [AddCommMonoid M] (p : Party) (f : Party → M) : ∑ p', f p' = f p + f p.other := by
  rw [← Finset.sum_pair p.ne_other]
  exact Finset.sum_congr (Finset.ext fun p' => by simpa using p.eq_or_other p') fun _ _ => rfl

/-- The pair in which `p` has `a` and the other party has `b`. -/
def Party.pair {α : Type} (p : Party) (a b : α) : Party → α := fun p' => if p' = p then a else b

@[simp] theorem Party.pair_self {α : Type} (p : Party) (a b : α) : p.pair a b p = a := ite_eq_left rfl
@[simp] theorem Party.pair_other {α : Type} (p : Party) (a b : α) : p.pair a b p.other = b := ite_eq_right p.other_ne

theorem Party.ex_pi {α : Type} (p : Party) (μ : Party → Law α) (φ : (Party → α) → ℝ) :
    (Law.pi μ).ex φ = (μ p).ex fun a => (μ p.other).ex fun b => φ (p.pair a b) := by
  have eta (v : Party → α) : p.pair (v p) (v p.other) = v :=
    funext fun p' => by rcases p.eq_or_other p' with rfl | rfl <;> simp
  let e : α × α ≃ (Party → α) := ⟨fun w => p.pair w.1 w.2, fun v => (v p, v p.other), fun w => by simp, eta⟩
  have all : Finset.univ = {p, p.other} := Finset.ext fun p' => by simpa using p.eq_or_other p'
  rw [Law.eq_map_of_mass_equiv e (μ := (μ p).prod (μ p.other)) (ν := Law.pi μ) fun w => by
    rw [Law.mass_pi, all, Finset.prod_pair p.ne_other, Law.mass_prod]; simp [e]]
  rfl

theorem Spends.costsAtMost {α : Type} {left : α → ℕ} {A : QueryAlg Query Answer α} {b : ℕ} (h : Spends left A b) :
    A.CostsAtMost Query.length b := by
  induction A generalizing b with
  | ret a => trivial
  | ask q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-- What is left of a budget may be spent afterwards. -/
theorem Spends.costsAtMost_bind {α β : Type} {left : α → ℕ} {A : QueryAlg Query Answer α}
    {f : α → QueryAlg Query Answer β} {b c : ℕ} (h : Spends left A b)
    (hf : ∀ a, (f a).CostsAtMost Query.length (left a + c)) : (A.bind f).CostsAtMost Query.length (b + c) := by
  induction A generalizing b with
  | ret a => exact (hf a).mono (Nat.add_le_add_right h c)
  | ask q k ih =>
    have := h.1
    exact ⟨by omega, fun r => (ih r (h.2 r)).mono (by omega)⟩

theorem Conversation.speak_cost {n : ℕ} (C : Conversation n) (m : C.Mem) (msgs : List C.Msg) :
    (C.speak m msgs).CostsAtMost Query.length n := (C.spends m msgs).costsAtMost.mono (C.budget_le m)

theorem Conversation.rest_cost {n : ℕ} (C : Conversation n) (k : ℕ) (msgs : List C.Msg) (m : Party → C.Mem) :
    (C.rest k msgs m).CostsAtMost Query.length (2 * n) := by
  suffices h : (C.rest k msgs m).CostsAtMost Query.length (∑ p, C.budget (m p)) by
    have := C.budget_le (m .alice); have := C.budget_le (m Party.alice.other)
    exact h.mono (by rw [Party.sum_eq .alice]; omega)
  induction k generalizing msgs m with
  | zero => trivial
  | succ k ih =>
    rw [Party.sum_eq (sender msgs.length)]
    exact (C.spends _ _).costsAtMost_bind fun out => (ih _ _).mono (by simp [Party.sum_eq (sender msgs.length)])

theorem Conversation.prefix_rest {n : ℕ} (C : Conversation n) (k : ℕ) (msgs : List C.Msg) (m : Party → C.Mem)
    (O : Table) : msgs <+: ((C.rest k msgs m).run O).1 := by
  induction k generalizing msgs m with
  | zero => exact List.prefix_refl _
  | succ k ih => rw [rest, QueryAlg.run_bind]; exact (List.prefix_append _ _).trans (ih _ _)

theorem Conversation.Broken.mono {n cost : ℕ} {C : Conversation n} {mode : Mode} {F : Format} {δ δ' : ℝ} (le : δ ≤ δ') :
    C.Broken mode F cost δ → C.Broken mode F cost δ'
  | ⟨L, parties, eve, E, cheap, close⟩ => ⟨L, parties, eve, E, cheap, close.mono le⟩

end Garbling
