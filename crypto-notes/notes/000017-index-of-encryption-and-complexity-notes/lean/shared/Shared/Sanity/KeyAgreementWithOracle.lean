import Shared.Cryptography.Ideal.Protocols
import Shared.Cryptography.Ideal.Simulation
import Shared.Cryptography.PublicKey.ProtocolOperations

/-!
# Key agreement with an oracle

Tests of `OracleProtocol`, its `Budget`, `error` and `success`, and of `QueryAlg.trace` and `Agrees`. The budget counts the
distinct queries of each party and misses none, memory does not help the parties, and the eavesdropper shares the oracle
but knows nothing of it in advance.
-/

noncomputable section
namespace Cryptography.Sanity.KeyAgreementWithOracle
open Complexity Filter Shared

variable {A B M K Q R : Type}

/-! ## The budget -/

section
open QueryAlg

/-- **The budget misses no query.** The messages and both keys are determined by the answers to the queries that are counted. -/
theorem counted_queries_determine_the_run (P : OracleProtocol Q R A B M K) {O O' : Q → R} {a : A} {b : B}
    (hA : ∀ q ∈ P.askedA O a b, O' q = O q) (hB : ∀ q ∈ P.askedB O a b, O' q = O q) :
    (P.withOracle O').transcript a b = (P.withOracle O).transcript a b ∧
      (P.keyA a ((P.withOracle O').transcript a b)).run O' = (P.keyA a ((P.withOracle O).transcript a b)).run O ∧
      (P.keyB b ((P.withOracle O').transcript a b)).run O' = (P.keyB b ((P.withOracle O).transcript a b)).run O :=
  have same := P.transcript_paste (O := O') (O₁ := O) (O₂ := O) (a := a) (b := b) rfl hA hB
  ⟨same, (P.viewA_congr same hA).2, (P.viewB_congr same hB).2⟩

/-- In turn `i` a party asks about `i`. For the key, Alice asks about 0 and 7, and Bob about 9. -/
def asking : OracleProtocol ℕ ℕ Unit Unit ℕ ℕ :=
  ⟨.pure (), .pure (), 3, fun _ t => query t.length, fun _ t => query t.length,
    fun _ _ => .ask 0 fun _ => query 7, fun _ _ => query 9⟩

/-- Each query is charged to the party who asks it, in a message or for the key. -/
theorem asking_asked (O : ℕ → ℕ) : asking.askedA O () () = [0, 2, 0, 7] ∧ asking.askedB O () () = [1, 9] := ⟨rfl, rfl⟩

/-- A repeated query is charged once, and distinct ones are charged separately. -/
theorem asking_budget (world : Law (ℕ → ℕ)) {qA qB : ℕ} : asking.Budget world qA qB ↔ 3 ≤ qA ∧ 2 ≤ qB := by
  have count (O : ℕ → ℕ) (inst : DecidableEq ℕ) : (@List.toFinset _ inst (asking.askedA O () ())).card = 3 ∧
      (@List.toFinset _ inst (asking.askedB O () ())).card = 2 := by
    obtain rfl : inst = instDecidableEqNat := Subsingleton.elim _ _
    rw [(asking_asked O).1, (asking_asked O).2]
    decide
  obtain ⟨O, hO⟩ := world.support_nonempty
  refine ⟨fun h => ?_, fun h O _ _ _ _ _ => ⟨(count O _).1.trans_le h.1, (count O _).2.trans_le h.2⟩⟩
  have := h O hO () (by simp [asking]) () (by simp [asking])
  exact ⟨(count O _).1.ge.trans this.1, (count O _).2.ge.trans this.2⟩

end

/-- A party with memory: each step reads a state in `S`, and sending a message renews it. -/
structure Party (Q R S M K : Type) where
  say : S → List M → QueryAlg Q R (M × S)
  key : S → List M → QueryAlg Q R K

/-- The messages so far, and for each party its state and the queries that it has asked. -/
structure Run (Q A B M : Type) where
  messages : List M
  alice : A × List Q
  bob : B × List Q

section Memory
variable (p : Party Q R A M K) (p' : Party Q R B M K)

/-- The first `i` steps of two parties with memory, who start in the states `a` and `b`. -/
def run (O : Q → R) (a : A) (b : B) : ℕ → Run Q A B M
  | 0 => ⟨[], (a, []), (b, [])⟩
  | i + 1 =>
    let r := run O a b i
    if i % 2 = 0 then
      let step := p.say r.alice.1 r.messages
      ⟨r.messages ++ [(step.run O).1], ((step.run O).2, r.alice.2 ++ step.asked O), r.bob⟩
    else
      let step := p'.say r.bob.1 r.messages
      ⟨r.messages ++ [(step.run O).1], r.alice, ((step.run O).2, r.bob.2 ++ step.asked O)⟩

/-- A party finds its state after `i` messages by running its earlier steps again. -/
def Party.replay (speaks : ℕ → Prop) [DecidablePred speaks] (a : A) (t : List M) : ℕ → QueryAlg Q R A
  | 0 => .ret a
  | i + 1 => if speaks i then (replay speaks a t i).bind fun s => (p.say s (t.take i)).map Prod.snd else replay speaks a t i

/-- The same parties without memory. -/
def forgetful (secretA : Law A) (secretB : Law B) (n : ℕ) : OracleProtocol Q R A B M K where
  secretA := secretA
  secretB := secretB
  messages := n
  sayA a t := (p.replay (· % 2 = 0) a t t.length).bind fun s => (p.say s t).map Prod.fst
  sayB b t := (p'.replay (¬· % 2 = 0) b t t.length).bind fun s => (p'.say s t).map Prod.fst
  keyA a t := (p.replay (· % 2 = 0) a t t.length).bind fun s => p.key s t
  keyB b t := (p'.replay (¬· % 2 = 0) b t t.length).bind fun s => p'.key s t

/-- **Memory does not help.** The parties without memory send the same messages, output the same keys, and ask no query
that the parties with memory do not ask. So `Budget` holds with the same bounds. -/
theorem memory_does_not_help (secretA : Law A) (secretB : Law B) (n : ℕ) (O : Q → R) (a : A) (b : B) :
    let P := forgetful p p' secretA secretB n
    let r := run p p' O a b n
    (P.withOracle O).transcript a b = r.messages ∧
      (P.keyA a r.messages).run O = (p.key r.alice.1 r.messages).run O ∧
      (P.keyB b r.messages).run O = (p'.key r.bob.1 r.messages).run O ∧
      P.askedA O a b ⊆ r.alice.2 ++ (p.key r.alice.1 r.messages).asked O ∧
      P.askedB O a b ⊆ r.bob.2 ++ (p'.key r.bob.1 r.messages).asked O := by
  intro P r
  have length (i : ℕ) : (run p p' O a b i).messages.length = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [run]; split_ifs <;> simp [ih]
  have replays (i : ℕ) (t : List M) (start : t.take i = (run p p' O a b i).messages) :
      ((p.replay (· % 2 = 0) a t i).run O, (p.replay (· % 2 = 0) a t i).asked O) = (run p p' O a b i).alice ∧
      ((p'.replay (¬· % 2 = 0) b t i).run O, (p'.replay (¬· % 2 = 0) b t i).asked O) = (run p p' O a b i).bob := by
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      have earlier : t.take i = (run p p' O a b i).messages := by
        have := congrArg (List.take i) start
        rw [List.take_take, min_eq_left i.le_succ, run] at this
        split_ifs at this <;> rwa [List.take_left' (length i)] at this
      obtain ⟨alice, bob⟩ := ih earlier
      rw [run, Party.replay, Party.replay]
      by_cases turn : i % 2 = 0 <;> simp [turn, earlier, ← alice, ← bob]
  have now (i : ℕ) := replays i _ (List.take_of_length_le (length i).le)
  have history (i : ℕ) : (P.withOracle O).history a b i = (run p p' O a b i).messages := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [OracleProtocol.history_succ, ih, run]
      split_ifs <;> simp [P, forgetful, length, ← (now i).1, ← (now i).2]
  have grows {i j : ℕ} (le : i ≤ j) : (run p p' O a b i).alice.2 ⊆ (run p p' O a b j).alice.2 ∧
      (run p p' O a b i).bob.2 ⊆ (run p p' O a b j).bob.2 := by
    induction le with
    | refl => exact ⟨List.Subset.refl _, List.Subset.refl _⟩
    | step _ ih =>
      rw [run]
      split_ifs
      exacts [⟨List.subset_append_of_subset_left _ ih.1, ih.2⟩, ⟨ih.1, List.subset_append_of_subset_left _ ih.2⟩]
  have transcript : (P.withOracle O).transcript a b = r.messages := history n
  refine ⟨transcript, ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
  · simp [P, r, forgetful, length, ← (now n).1]
  · simp [P, r, forgetful, length, ← (now n).2]
  · rcases P.mem_askedA.1 hq with ⟨i, lt, turn, hq⟩ | hq
    · refine List.mem_append_left _ ((grows (Nat.succ_le_of_lt lt)).1 ?_)
      rw [history] at hq
      rw [run, ite_eq_left turn]
      simpa [P, forgetful, length, ← (now i).1] using hq
    · rw [transcript] at hq
      simpa [P, r, forgetful, length, ← (now n).1] using hq
  · rcases P.mem_askedB.1 hq with ⟨i, lt, turn, hq⟩ | hq
    · refine List.mem_append_left _ ((grows (Nat.succ_le_of_lt lt)).2 ?_)
      rw [history] at hq
      rw [run, ite_eq_right turn]
      simpa [P, forgetful, length, ← (now i).2] using hq
    · rw [transcript] at hq
      simpa [P, r, forgetful, length, ← (now n).2] using hq

end Memory

/-! ## The eavesdropper -/

section
open QueryAlg

/-- Both parties take the oracle's answer to `q` as their key. -/
def sameQuery (q : Q) : OracleProtocol Q R Unit Unit Unit R :=
  ⟨.pure (), .pure (), 0, fun _ _ => .ret (), fun _ _ => .ret (), fun _ _ => query q, fun _ _ => query q⟩

/-- All three parties share one oracle: the keys agree, and one query finds them. -/
theorem sameQuery_shared (q : Q) (world : Law (Q → R)) :
    (sameQuery q).error world = 0 ∧ (sameQuery q).success world (fun _ => query q) = 1 :=
  ⟨(world.ex_congr fun _ => Law.pr_eq_zero (.pure ()) fun _ ne => ne rfl).trans (world.ex_const 0),
    (world.ex_congr fun _ => Law.pr_eq_one (.pure ()) fun _ => rfl).trans (world.ex_const 1)⟩

/-- The eavesdropper knows nothing about the oracle in advance: without a query she can only guess. -/
theorem sameQuery_hidden [Finite Q] [Fintype R] [Nonempty R] (q : Q) (E : List Unit → QueryAlg Q R R)
    (silent : ∀ t, (E t).AtMost 0) : (sameQuery q).success (randomOracle Q R) E = 1 / Fintype.card R := by
  obtain ⟨r, eq⟩ : ∃ r, E [] = .ret r := by
    have := silent []
    cases h : E [] with
    | ret r => exact ⟨r, rfl⟩
    | ask _ _ => exact absurd (show (QueryAlg.ask _ _).AtMost 0 from h ▸ this) id
  show ((unif (Q → R)).pr fun O => (E []).run O = O q) = _
  rw [eq, unif_fun, ← pr_unif_eq r]
  exact (Law.pr_pi_apply (fun _ : Q => unif R) q (r = ·)).trans (Law.pr_congr _ fun _ => eq_comm)

/-- An eavesdropper who reads the whole oracle finds Alice's key as well as Bob does. -/
theorem reading_everything_wins [Fintype Q] (P : OracleProtocol Q R A B M K) (world : Law (Q → R)) :
    ∃ E : List M → QueryAlg Q R K, (∀ t, (E t).AtMost (Fintype.card Q)) ∧ 1 - P.error world ≤ P.success world E := by
  obtain ⟨table, few, reads⟩ := HasQueries.pi fun x : Q => HasQueries.query (R := R) x
  choose eve wins using fun O => (P.withOracle O).exists_eavesdropper
  refine ⟨fun t => table.map fun O => eve O t, fun t => (few.map _).mono (by simp), ?_⟩
  rw [OracleProtocol.error, ← world.ex_const 1, ← Law.ex_sub]
  refine world.ex_mono fun O => (wins O).trans_eq ?_
  simp only [run_map, reads]
  rfl

end

/-- Some fixed guess finds the key with probability at least `1 / |K|`. -/
theorem exists_guess [Fintype K] [Nonempty K] (P : OracleProtocol Q R A B M K) (world : Law (Q → R)) :
    ∃ k, 1 / Fintype.card K ≤ P.success world fun _ => .ret k := by
  obtain ⟨k, hk⟩ := (unif K).exists_ex_le fun k => P.success world fun _ => .ret k
  refine ⟨k, le_trans (le_of_eq ?_) hk⟩
  simp only [OracleProtocol.success, QueryAlg.run_ret]
  rw [Law.ex_comm]
  refine ((world.ex_congr fun O => ?_).trans (world.ex_const _)).symm
  rw [Law.ex_comm]
  refine (P.secretA.ex_congr fun a => ?_).trans (P.secretA.ex_const _)
  refine (Law.ex_comm (unif K) P.secretB _).trans ((P.secretB.ex_congr fun b => ?_).trans (P.secretB.ex_const _))
  exact pr_unif_eq _

/-! ## Traces -/

/-- The trace lists the queries in order, each with its answer. The second query here is the answer to the first. -/
theorem trace_adaptive (O : ℕ → ℕ) : (QueryAlg.ask 5 .query : QueryAlg ℕ ℕ ℕ).trace O = [(5, O 5), (O 5, O (O 5))] := rfl

/-- No oracle agrees with two different answers to one query. -/
theorem agrees_unique {O : Q → R} {τ : List (Q × R)} (h : Agrees O τ) {q : Q} {r r' : R} (hr : (q, r) ∈ τ)
    (hr' : (q, r') ∈ τ) : r = r' := (h _ hr).symm.trans (h _ hr')

end Cryptography.Sanity.KeyAgreementWithOracle
