import Garbling.Definitions.Basic
import Garbling.Separation.Algorithms
import Shared.Cryptography.Ideal.Protocols
import Shared.Probability.Basic

/-! # Running a protocol privately, over another oracle, and many times at once -/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical

variable {Q R Q' R' A B M K : Type} (P : OracleProtocol Q R A B M K)

/-! ## Playing both sides -/

abbrev secrets : Law (A × B) := P.secretA.prod P.secretB

/-- Compute the first `i` messages. -/
def talk (s : A × B) : ℕ → QueryAlg Q R (List M)
  | 0 => .ret []
  | i + 1 => (talk s i).bind fun tr =>
    (if i % 2 = 0 then P.sayA s.1 tr else P.sayB s.2 tr).bind fun m => .ret (tr ++ [m])

/-- Compute the transcript and the two keys. -/
def play (s : A × B) : QueryAlg Q R (List M × K × K) :=
  (talk P s P.messages).bind fun tr => (P.keyA s.1 tr).bind fun kA => (P.keyB s.2 tr).bind fun kB => .ret (tr, kA, kB)

/-- The different queries of an execution cost at most `n`. -/
def Cheap (cost : Q → ℕ) (n : ℕ) : Prop := ∀ s ∈ (secrets P).support, ∀ O, Within cost (· ∈ (play P s).asked O) n

variable {P} {O : Q → R} {cost : Q → ℕ} {n t : ℕ} {q : Q}

theorem run_talk (s : A × B) (i : ℕ) : (talk P s i).run O = (P.withOracle O).history s.1 s.2 i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [OracleProtocol.history_succ, talk, QueryAlg.run_bind, ih]; split_ifs <;> simp

theorem execution_eq : execution P O = (secrets P).map fun s => (play P s).run O := by
  simp only [play, QueryAlg.run_bind, run_talk]; rfl

theorem mem_asked_talk {s : A × B} {k : ℕ} : q ∈ (talk P s k).asked O ↔
    ∃ i < k, q ∈ (if i % 2 = 0 then P.sayA s.1 ((talk P s i).run O) else P.sayB s.2 ((talk P s i).run O)).asked O := by
  induction k with
  | zero => simp [talk]
  | succ k ih => rw [Nat.exists_lt_succ_right, ← ih]; simp [talk]

theorem mem_asked_play {s : A × B} : q ∈ (play P s).asked O ↔ q ∈ P.askedA O s.1 s.2 ∨ q ∈ P.askedB O s.1 s.2 := by
  simp only [play, QueryAlg.asked_bind, QueryAlg.asked_ret, List.append_nil, List.mem_append, mem_asked_talk, run_talk,
    OracleProtocol.mem_askedA, OracleProtocol.mem_askedB]
  constructor
  · rintro (⟨i, lt, h⟩ | h | h)
    · split_ifs at h with even
      exacts [.inl (.inl ⟨i, lt, even, h⟩), .inr (.inl ⟨i, lt, even, h⟩)]
    exacts [.inl (.inr h), .inr (.inr h)]
  · rintro ((⟨i, lt, even, h⟩ | h) | ⟨i, lt, odd, h⟩ | h)
    exacts [.inl ⟨i, lt, by rwa [ite_eq_left even]⟩, .inr (.inl h), .inl ⟨i, lt, by rwa [ite_eq_right odd]⟩, .inr (.inr h)]

theorem cheap_of_protocolCost (h : ProtocolCost P cost n) : Cheap P cost n := fun s hs O =>
  ((Within.finset _).or (Within.finset _)).mono (fun q hq => by simpa using mem_asked_play.1 hq)
    (h O s.1 (Law.mem_support_prod.1 hs).1 s.2 (Law.mem_support_prod.1 hs).2)

theorem Cheap.protocolCost (h : Cheap P cost n) : ProtocolCost P cost (n + n) := fun O a ha b hb =>
  have few := h (a, b) (Law.mem_support_prod.2 ⟨ha, hb⟩) O
  Nat.add_le_add (few.sum_le fun _ hq => mem_asked_play.2 (.inl (List.mem_toFinset.1 hq)))
    (few.sum_le fun _ hq => mem_asked_play.2 (.inr (List.mem_toFinset.1 hq)))

/-! ## Serving the calls of a protocol by algorithms -/

/-- The protocol `P`, with each call `q` served by the algorithm `C q`. -/
def compile (P : OracleProtocol Q R A B M K) (C : Q → QueryAlg Q' R' R) : OracleProtocol Q' R' A B M K where
  secretA := P.secretA
  secretB := P.secretB
  messages := P.messages
  sayA a tr := (P.sayA a tr).subst C
  sayB b tr := (P.sayB b tr).subst C
  keyA a tr := (P.keyA a tr).subst C
  keyB b tr := (P.keyB b tr).subst C

variable {C : Q → QueryAlg Q' R' R}

theorem play_compile (s : A × B) : play (compile P C) s = (play P s).subst C := by
  have bind {α β : Type} (X : QueryAlg Q R α) (f : α → QueryAlg Q R β) :
      (X.bind f).subst C = (X.subst C).bind fun a => (f a).subst C := by
    induction X <;> simp [QueryAlg.subst, QueryAlg.bind_assoc, *]
  have talks (i : ℕ) : talk (compile P C) s i = (talk P s i).subst C := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [talk, ih, bind, apply_ite (QueryAlg.subst C)]; rfl
  simp only [play, talks, bind]; rfl

theorem execution_compile (O : Q' → R') : execution (compile P C) O = execution P fun q => (C q).run O := by
  simp only [execution_eq, play_compile, QueryAlg.run_subst]; rfl

theorem Cheap.compile {cost' : Q' → ℕ} {c : ℕ} (h : Cheap P cost n)
    (each : ∀ q, cost q ≤ n → (C q).CostsAtMost cost' (c * cost q)) : Cheap (compile P C) cost' (c * n) := fun s hs O =>
  have few := h s hs fun q => (C q).run O
  (few.bind fun q asked => .asked (each q (few.cost_le asked)) O).mono (by simp [play_compile]) le_rfl

/-! ## The protocol `Π'` of Lemma 7.5 -/

/-- The fraction of the `t` events that occur. -/
def frequency (E : Fin t → Prop) : ℝ := (∑ i, if E i then 1 else 0) / t

/-- The parties run `P` independently `t` times, and output their lists of keys. Bob also runs both sides privately `t`
times, and appends the fraction of these runs in which the keys agree. -/
def repeated (P : OracleProtocol Q R A B M K) (t : ℕ) :
    OracleProtocol Q R (Fin t → A) ((Fin t → B) × (Fin t → A × B)) (Fin t → M) ((Fin t → K) × ℝ) where
  secretA := P.secretA.iid _
  secretB := (P.secretB.iid _).prod ((secrets P).iid _)
  messages := P.messages
  sayA a tr := tuple fun i => P.sayA (a i) (tr.map (· i))
  sayB b tr := tuple fun i => P.sayB (b.1 i) (tr.map (· i))
  keyA a tr := (tuple fun i => P.keyA (a i) (tr.map (· i))).map (·, 0)
  keyB b tr := (tuple fun i => P.keyB (b.1 i) (tr.map (· i))).bind fun keys =>
    (tuple fun i => play P (b.2 i)).map fun runs => (keys, frequency fun i => (runs i).2.1 = (runs i).2.2)

/-- The transcript that consists of the given ones, side by side. -/
def merge : (Fin t → List M) → List (Fin t → M) := Function.invFun fun tr i => tr.map (· i)

theorem merge_map (pos : 0 < t) (tr : List (Fin t → M)) : (merge fun i => tr.map (· i)) = tr := by
  refine Function.leftInverse_invFun (f := fun (tr : List (Fin t → M)) i => tr.map (· i)) (fun tr tr' h => ?_) tr
  refine List.ext_getElem (by simpa using congr(($h ⟨0, pos⟩).length)) fun j h₁ h₂ => funext fun i => ?_
  simpa [h₁, h₂] using congrArg (·[j]?) (congrFun h i)

/-- The outcome of the repeated protocol, from the public and the private runs. -/
def combine (runs own : Fin t → List M × K × K) : List (Fin t → M) × ((Fin t → K) × ℝ) × (Fin t → K) × ℝ :=
  (merge fun i => (runs i).1, (fun i => (runs i).2.1, 0),
    fun i => (runs i).2.2, frequency fun i => (own i).2.1 = (own i).2.2)

theorem run_talk_repeated (s) (k : ℕ) (i : Fin t) :
    ((talk (repeated P t) s k).run O).map (· i) = (talk P (s.1 i, s.2.1 i) k).run O := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [talk, QueryAlg.run_bind, QueryAlg.run_ret, List.map_append, ← ih]
    generalize (talk (repeated P t) s k).run O = tr
    split_ifs <;> simp [repeated]

theorem run_play_repeated (pos : 0 < t) (s) : (play (repeated P t) s).run O =
    combine (fun i => (play P (s.1 i, s.2.1 i)).run O) fun i => (play P (s.2.2 i)).run O := by
  have each (i) : (play P (s.1 i, s.2.1 i)).run O = let tr := ((talk (repeated P t) s P.messages).run O).map (· i)
      (tr, (P.keyA (s.1 i) tr).run O, (P.keyB (s.2.1 i) tr).run O) := by simp [play, run_talk_repeated]
  rw [play, QueryAlg.run_bind, funext each, show (repeated P t).messages = P.messages from rfl]
  generalize (talk (repeated P t) s P.messages).run O = tr
  simp [combine, repeated, merge_map pos]

/-- The public and the private runs are all independent. -/
theorem ex_execution_repeated (pos : 0 < t) (φ) : (execution (repeated P t) O).ex φ =
    ((execution P O).iid (Fin t)).ex fun runs => ((execution P O).iid (Fin t)).ex fun own => φ (combine runs own) := by
  simp only [execution_eq, Law.iid, Law.pi_map, Law.ex_map, run_play_repeated pos]
  conv_rhs => arg 1; rw [Law.pi_prod]
  rfl

theorem Cheap.repeated (h : Cheap P cost n) (t : ℕ) : Cheap (repeated P t) cost (t * n + t * n) := by
  intro s hs O
  obtain ⟨ha, hs⟩ := Law.mem_support_prod.1 hs
  obtain ⟨hb, hown⟩ := Law.mem_support_prod.1 hs
  refine ((Within.exists_fin fun i => h (s.1 i, s.2.1 i)
    (Law.mem_support_prod.2 ⟨Law.mem_support_pi.1 ha i, Law.mem_support_pi.1 hb i⟩) O).or
    (Within.exists_fin fun i => h (s.2.2 i) (Law.mem_support_pi.1 hown i) O)).mono (fun q hq => ?_) le_rfl
  have parts {A B M K : Type} (P : OracleProtocol Q R A B M K) (s) : q ∈ (play P s).asked O ↔
      q ∈ (talk P s P.messages).asked O ∨ q ∈ (P.keyA s.1 ((talk P s P.messages).run O)).asked O ∨
        q ∈ (P.keyB s.2 ((talk P s P.messages).run O)).asked O := by simp [play]
  rcases (parts _ _).1 hq with hq | hq | hq
  · obtain ⟨k, lt, hq⟩ := mem_asked_talk.1 hq
    split_ifs at hq with even <;> obtain ⟨i, hq⟩ := (mem_asked_tuple _ _).1 hq <;> rw [run_talk_repeated] at hq <;>
      exact .inl ⟨i, (parts _ _).2 (.inl (mem_asked_talk.2 ⟨k, lt, by simpa only [even, ite_true, ite_false] using hq⟩))⟩
  · obtain ⟨i, hq⟩ := (mem_asked_tuple _ _).1 (QueryAlg.asked_map (O := O) _ _ ▸ hq)
    rw [run_talk_repeated] at hq
    exact .inl ⟨i, (parts _ _).2 (.inr (.inl hq))⟩
  · have key (tr) : q ∈ ((Separation.repeated P t).keyB s.2 tr).asked O ↔
        (∃ i, q ∈ (P.keyB (s.2.1 i) (tr.map (· i))).asked O) ∨ ∃ i, q ∈ (play P (s.2.2 i)).asked O := by
      simp [Separation.repeated]
    refine ((key _).1 hq).imp (fun ⟨i, hq⟩ => ⟨i, (parts _ _).2 (.inr (.inr ?_))⟩) id
    rwa [run_talk_repeated] at hq

end Garbling.Separation
