import Garbling.Common.Conversation
import Garbling.Definitions.Attack
import Shared.Cryptography.Ideal.Protocols

/-!
# Every protocol is a conversation

Each party remembers the answers that it has received, and stops asking when its budget runs out, which never happens in
a real execution. After the last message the parties send blanks, and use these rounds to compute their keys.
-/

noncomputable section
namespace Garbling.NormalForm
open Cryptography Classical

variable {α β A B M K : Type}

/-- The queries that a party has asked, with their answers. -/
structure Cache where
  asked : Finset Query
  answer : Table

/-- What is left of the budget `n`. -/
def Cache.left (n : ℕ) (c : Cache) : ℕ := n - ∑ q ∈ c.asked, q.length

/-- Run an algorithm without repeating a query, and without spending more than `n` in all. -/
def cached (n : ℕ) (done : α → Cache → β) : QueryAlg Query Answer α → Cache → QueryAlg Query Answer β
  | .ret a, c => .ret (done a c)
  | .ask q k, c =>
    if q ∉ c.asked ∧ q.length ≤ c.left n then
      .ask q fun r => cached n done (k r) ⟨insert q c.asked, Function.update c.answer q r⟩
    else cached n done (k (c.answer q)) c

theorem spends_cached {n : ℕ} {done : α → Cache → β} {left : β → ℕ} (h : ∀ a c, left (done a c) = c.left n)
    (alg : QueryAlg Query Answer α) (c : Cache) : Spends left (cached n done alg c) (c.left n) := by
  induction alg generalizing c with
  | ret a => exact (h a c).le
  | ask q k ih =>
    rw [cached]
    split_ifs with new
    · refine ⟨new.2, fun r => ?_⟩
      have := ih r ⟨insert q c.asked, Function.update c.answer q r⟩
      rwa [Cache.left, Finset.sum_insert new.1, Nat.add_comm, ← Nat.sub_sub] at this
    · exact ih _ c

/-- The cache holds answers of `O` to queries in `S`. -/
def Cache.Within (c : Cache) (O : Table) (S : Finset Query) : Prop := ∀ q ∈ c.asked, q ∈ S ∧ c.answer q = O q

/-- If the queries of a run are among a set that is within the budget, then the cache changes nothing. -/
theorem run_cached {n : ℕ} (done : α → Cache → β) {O : Table} {S : Finset Query} (cheap : ∑ q ∈ S, q.length ≤ n)
    {alg : QueryAlg Query Answer α} (inside : ∀ q ∈ alg.asked O, q ∈ S) {c : Cache} (h : c.Within O S) :
    ∃ c' : Cache, c'.Within O S ∧ (cached n done alg c).run O = done (alg.run O) c' := by
  induction alg generalizing c with
  | ret a => exact ⟨c, h, rfl⟩
  | ask q k ih =>
    obtain ⟨mem, inside⟩ := List.forall_mem_cons.1 inside
    rw [cached]
    by_cases old : q ∈ c.asked
    · rw [ite_eq_right fun new => new.1 old, (h q old).2]
      exact ih _ inside h
    · have := Finset.sum_le_sum_of_subset (f := Query.length) (Finset.insert_subset mem fun q hq => (h q hq).1)
      rw [Finset.sum_insert old] at this
      rw [ite_eq_left ⟨old, Nat.le_sub_of_add_le (this.trans cheap)⟩]
      refine ih _ inside fun p hp => ?_
      by_cases e : p = q
      · simpa [e] using mem
      · simpa [e] using h p (by simpa [e] using hp)

/-- What a party remembers from one round to the next. -/
structure Mem (A B K : Type) where
  secret : A ⊕ B
  cache : Cache
  key : K

variable [Inhabited K] (P : OracleProtocol Query Answer A B M K)

/-- A party sends its next message or, if the protocol is over, computes its key. -/
def speak (n : ℕ) (m : Mem A B K) (msgs : List (Option M)) : QueryAlg Query Answer (Option M × Mem A B K) :=
  if msgs.length < P.messages then
    cached n (fun msg c => (some msg, ⟨m.secret, c, m.key⟩)) (m.secret.elim P.sayA P.sayB (msgs.filterMap id)) m.cache
  else cached n (fun key c => (none, ⟨m.secret, c, key⟩)) (m.secret.elim P.keyA P.keyB (msgs.filterMap id)) m.cache

def blank (secret : A ⊕ B) : Mem A B K := ⟨secret, ⟨∅, fun _ => .error⟩, default⟩

/-- The protocol, as a conversation of `n` rounds. -/
abbrev conversation (n : ℕ) : Conversation n where
  Mem := Mem A B K
  Msg := Option M
  Key := K
  start
    | .alice => P.secretA.map fun a => blank (.inl a)
    | .bob => P.secretB.map fun b => blank (.inr b)
  speak := speak P n
  key m := m.key
  budget m := m.cache.left n
  budget_le _ := Nat.sub_le _ _
  spends m msgs := by unfold speak; split_ifs <;> exact spends_cached (by intros; rfl) _ _

/-- The first `i` messages of a transcript that is padded with blanks. -/
def pad (i : ℕ) (tr : List M) : List (Option M) := (List.range i).map (tr[·]?)

@[simp] theorem length_pad (i : ℕ) (tr : List M) : (pad i tr).length = i := by simp [pad]

theorem pad_succ (i : ℕ) (tr : List M) : pad (i + 1) tr = pad i tr ++ [tr[i]?] := by simp [pad, List.range_succ]

theorem filterMap_pad (i : ℕ) (tr : List M) : (pad i tr).filterMap id = tr.take i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pad_succ, List.filterMap_append, ih, List.take_add_one]; cases tr[i]? <;> rfl

omit [Inhabited K] in
theorem take_history (P : Protocol A B M K) (a : A) (b : B) {i j : ℕ} (le : i ≤ j) :
    (P.history a b j).take i = P.history a b i := by
  induction le with
  | refl => exact List.take_of_length_le (P.length_history' a b i).le
  | step le ih => rwa [Protocol.history, List.take_append_of_le_length (by rwa [P.length_history'])]

variable (O : Table) (a : A) (b : B)

/-- The memory of the party `p` belongs to the execution with the oracle `O` and the secrets `a` and `b`. -/
def Fits (p : Party) (m : Mem A B K) : Prop :=
  m.secret = Party.alice.pair (.inl a) (.inr b) p ∧
    m.cache.Within O (Party.alice.pair (P.askedA O a b) (P.askedB O a b) p).toFinset

def keyOf : Party → K :=
  Party.alice.pair ((P.keyA a ((P.withOracle O).transcript a b)).run O)
    ((P.keyB b ((P.withOracle O).transcript a b)).run O)

variable {P O a b} {n : ℕ}
  (cheap : ∑ q ∈ (P.askedA O a b).toFinset, q.length + ∑ q ∈ (P.askedB O a b).toFinset, q.length ≤ n)
include cheap

omit [Inhabited K] in
/-- One round of the conversation sends the next message of the protocol, or computes a key. -/
theorem run_speak {i : ℕ} {m : Mem A B K} (h : Fits P O a b (sender i) m) :
    ∃ m', (speak P n m (pad i ((P.withOracle O).transcript a b))).run O = (((P.withOracle O).transcript a b)[i]?, m') ∧
      Fits P O a b (sender i) m' ∧ (P.messages ≤ i → m'.key = keyOf P O a b (sender i)) := by
  have cheap : ∑ q ∈ (Party.alice.pair (P.askedA O a b) (P.askedB O a b) (sender i)).toFinset, q.length ≤ n := by
    unfold Party.pair; split_ifs <;> omega
  have length : ((P.withOracle O).transcript a b).length = P.messages := Protocol.length_history' _ _ _ _
  rw [speak, length_pad, filterMap_pad]
  split_ifs with early
  · have take {j} (le : j ≤ P.messages) : ((P.withOracle O).transcript a b).take j = _ := take_history _ a b le
    rw [take early.le]
    obtain ⟨c, hc, e⟩ := run_cached (fun msg c => (some msg, (⟨m.secret, c, m.key⟩ : Mem A B K))) cheap
      (alg := m.secret.elim P.sayA P.sayB ((P.withOracle O).history a b i)) (fun q hq => by
        rw [h.1] at hq
        by_cases even : i % 2 = 0 <;> simp only [sender, even, ite_true, ite_false] at hq ⊢
        · exact List.mem_toFinset.2 (P.mem_askedA.2 (.inl ⟨i, early, even, hq⟩))
        · exact List.mem_toFinset.2 (P.mem_askedB.2 (.inl ⟨i, early, even, hq⟩))) h.2
    refine ⟨⟨m.secret, c, m.key⟩, e.trans (Prod.ext ?_ rfl), ⟨h.1, hc⟩, fun late => absurd early (by omega)⟩
    rw [← List.getElem?_take_of_lt (Nat.lt_succ_self i), take early, OracleProtocol.history_succ, h.1]
    by_cases even : i % 2 = 0 <;> simp [sender, even, Party.pair, Protocol.length_history']
  · rw [List.take_of_length_le (by omega), List.getElem?_eq_none (by omega)]
    obtain ⟨c, hc, e⟩ := run_cached (fun key c => ((none : Option M), (⟨m.secret, c, key⟩ : Mem A B K))) cheap
      (alg := m.secret.elim P.keyA P.keyB ((P.withOracle O).transcript a b)) (fun q => by
        rw [h.1]
        cases sender i
        · exact fun hq => List.mem_toFinset.2 (P.mem_askedA.2 (.inr hq))
        · exact fun hq => List.mem_toFinset.2 (P.mem_askedB.2 (.inr hq))) h.2
    exact ⟨_, e, ⟨h.1, hc⟩, fun _ => by rw [h.1]; cases sender i <;> rfl⟩

theorem run_rest (k : ℕ) {i : ℕ} {m : Party → Mem A B K} (enough : P.messages + 2 ≤ i + k)
    (fits : ∀ p, Fits P O a b p (m p))
    (keys : ∀ j < i, P.messages ≤ j → (m (sender j)).key = keyOf P O a b (sender j)) :
    ((conversation P n).rest k (pad i ((P.withOracle O).transcript a b)) m).run O =
      (pad (i + k) ((P.withOracle O).transcript a b), keyOf P O a b .alice, keyOf P O a b .bob) := by
  induction k generalizing i m with
  | zero =>
    have hA := keys (P.messages + P.messages % 2) (by omega) (by omega)
    have hB := keys (P.messages + (P.messages + 1) % 2) (by omega) (by omega)
    rw [sender, ite_eq_left (by omega)] at hA
    rw [sender, ite_eq_right (by omega)] at hB
    rw [← hA, ← hB]; rfl
  | succ k ih =>
    obtain ⟨m', e, fits', key⟩ := run_speak cheap (fits (sender i))
    simp only [Conversation.rest, QueryAlg.run_bind, length_pad, e, ← pad_succ]
    rw [show i + (k + 1) = i + 1 + k by omega]
    refine ih (by omega) (fun p => ?_) fun j lt late => ?_
    · by_cases h : p = sender i
      · simpa [h] using fits'
      · simpa [h] using fits p
    · by_cases h : sender j = sender i
      · simpa [h] using key (by omega)
      · have : j ≠ i := fun e => h (e ▸ rfl)
        simpa [h] using keys j (by omega) late

omit cheap in
/-- The conversation has the outcome of the protocol, with the transcript padded. -/
theorem outcome_conversation (cost : ProtocolCost P Query.length n) (enough : P.messages + 2 ≤ n) (O : Table) :
    (conversation P n).outcome O = (execution P O).map fun o => (pad n o.1, o.2) := by
  refine Law.ext' fun φ => ?_
  rw [Conversation.outcome, Law.ex_map, Party.alice.ex_pi]
  refine P.secretA.ex_congr_support fun a ha => P.secretB.ex_congr_support fun b hb => congrArg φ ?_
  have := run_rest (by convert cost O a ha b hb) (P := P) (O := O) (a := a) (b := b) (n := n) n (i := 0)
    (m := Party.alice.pair (blank (.inl a)) (blank (.inr b))) (by omega)
    (fun p => by cases p <;> exact ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩) (by simp)
  rw [Nat.zero_add] at this
  exact this

end Garbling.NormalForm
