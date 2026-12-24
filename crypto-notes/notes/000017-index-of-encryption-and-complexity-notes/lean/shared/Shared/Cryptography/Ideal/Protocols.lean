import Shared.Cryptography.Definitions.OracleProtocols
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# Executions of a protocol can be cut and pasted

Alice's half of one execution and Bob's half of another, with the same messages, make an execution for every oracle that agrees
with both halves. Without queries it follows that an eavesdropper guesses Alice's key as well as Bob does.
-/

noncomputable section
namespace Cryptography

variable {Q R A B M K : Type}

namespace Protocol
variable (P : Protocol A B M K) {a a' : A} {b b' : B} {i j : ℕ}

@[simp] theorem length_history' (a : A) (b : B) (i : ℕ) : (P.history a b i).length = i := by
  induction i <;> simp [history, *]

/-- Executions that agree up to message `j` agree up to every earlier message. -/
theorem history_eq_of_le {P P' : Protocol A B M K} (h : P.history a b j = P'.history a' b' j) (le : i ≤ j) :
    P.history a b i = P'.history a' b' i := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (List.append_inj_left' h rfl)

/-- The secrets that give one transcript form a rectangle. -/
theorem transcript_rectangle (h : P.transcript a b' = P.transcript a' b) : P.transcript a b = P.transcript a b' := by
  suffices ∀ i ≤ P.messages, P.history a b i = P.history a b' i from this _ le_rfl
  intro i le
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih (Nat.le_of_succ_le le)
    by_cases turn : i % 2 = 0
    · simp [history, next, turn, ih]
    · rw [history_eq_of_le h le]
      simp [history, next, turn, ih.trans (history_eq_of_le h (Nat.le_of_succ_le le))]

/-- **No key agreement against an unbounded eavesdropper.** -/
theorem exists_eavesdropper : ∃ E : List M → K,
    1 - P.error ≤ P.secretA.ex fun a => P.secretB.pr fun b => E (P.transcript a b) = P.keyA a (P.transcript a b) := by
  classical
  -- Eve picks the key that is likeliest among those of Alice's secrets that fit the transcript.
  let weight (t : List M) (k : K) : ℝ := P.secretA.pr fun a => (∃ b, P.transcript a b = t) ∧ k = P.keyA a t
  choose best _ isBest using fun t => P.secretB.support.exists_max_image (fun b => weight t (P.keyB b t))
    P.secretB.support_nonempty
  have split b (g : List M → K) : (P.secretA.pr fun a => g (P.transcript a b) = P.keyA a (P.transcript a b)) =
      ∑ t ∈ P.secretA.support.image (P.transcript · b), weight t (g t) := by
    simp only [weight, Law.pr_eq, ← Law.ex_sum]
    refine Law.ex_congr_support _ fun a ha => ?_
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem (P.transcript · b) ha)]
    · simp
    · intro t ht ne
      obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 ht
      exact ite_eq_right fun ⟨⟨b', e⟩, _⟩ => ne ((P.transcript_rectangle e).trans e).symm
  refine ⟨fun t => P.keyB (best t) t, ?_⟩
  have agree : 1 - P.error =
      P.secretA.ex fun a => P.secretB.pr fun b => P.keyB b (P.transcript a b) = P.keyA a (P.transcript a b) := by
    simp only [error, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const, sub_sub_cancel]
    exact Law.ex_congr _ fun _ => Law.pr_congr _ fun _ => eq_comm
  refine (agree.trans (Law.ex_comm _ _ _)).trans_le (le_trans ?_ (Law.ex_comm _ _ _).le)
  exact P.secretB.ex_mono_support fun b hb => (split b (P.keyB b)).trans_le
    ((Finset.sum_le_sum fun t _ => isBest t b hb).trans (split b fun t => P.keyB (best t) t).ge)

end Protocol

namespace OracleProtocol
open QueryAlg
variable (P : OracleProtocol Q R A B M K) {O O₁ O₂ : Q → R} {a a' : A} {b b' : B} {q : Q}

theorem mem_askedA : q ∈ P.askedA O a b ↔
    (∃ i < P.messages, i % 2 = 0 ∧ q ∈ (P.sayA a ((P.withOracle O).history a b i)).asked O) ∨
      q ∈ (P.keyA a ((P.withOracle O).transcript a b)).asked O := by simp [askedA]

theorem mem_askedB : q ∈ P.askedB O a b ↔
    (∃ i < P.messages, i % 2 ≠ 0 ∧ q ∈ (P.sayB b ((P.withOracle O).history a b i)).asked O) ∨
      q ∈ (P.keyB b ((P.withOracle O).transcript a b)).asked O := by simp [askedB]

theorem history_succ (O : Q → R) (a : A) (b : B) (i : ℕ) : (P.withOracle O).history a b (i + 1) =
    (P.withOracle O).history a b i ++ [if i % 2 = 0 then (P.sayA a ((P.withOracle O).history a b i)).run O
      else (P.sayB b ((P.withOracle O).history a b i)).run O] := by
  rw [Protocol.history, Protocol.next, Protocol.length_history']
  rfl

/-- Alice's queries and key depend only on her secret, the messages and the answers that she sees. -/
theorem viewA_congr (same : (P.withOracle O).transcript a b = (P.withOracle O₁).transcript a b')
    (h : ∀ q ∈ P.askedA O₁ a b', O q = O₁ q) : P.askedA O a b = P.askedA O₁ a b' ∧
      (P.keyA a ((P.withOracle O).transcript a b)).run O = (P.keyA a ((P.withOracle O₁).transcript a b')).run O₁ := by
  have last q hq := h q (P.mem_askedA.2 (.inr hq))
  rw [askedA, askedA, same, asked_congr last, run_congr last]
  refine ⟨congrArg (· ++ _) (congrArg List.flatten (List.map_congr_left fun i hi => ?_)), rfl⟩
  rw [Protocol.history_eq_of_le (j := P.messages) same (List.mem_range.1 hi).le]
  split_ifs with turn
  exacts [asked_congr fun q hq => h q (P.mem_askedA.2 (.inl ⟨i, List.mem_range.1 hi, turn, hq⟩)), rfl]

/-- The same for Bob. -/
theorem viewB_congr (same : (P.withOracle O).transcript a b = (P.withOracle O₂).transcript a' b)
    (h : ∀ q ∈ P.askedB O₂ a' b, O q = O₂ q) : P.askedB O a b = P.askedB O₂ a' b ∧
      (P.keyB b ((P.withOracle O).transcript a b)).run O = (P.keyB b ((P.withOracle O₂).transcript a' b)).run O₂ := by
  have last q hq := h q (P.mem_askedB.2 (.inr hq))
  rw [askedB, askedB, same, asked_congr last, run_congr last]
  refine ⟨congrArg (· ++ _) (congrArg List.flatten (List.map_congr_left fun i hi => ?_)), rfl⟩
  rw [Protocol.history_eq_of_le (j := P.messages) same (List.mem_range.1 hi).le]
  split_ifs with turn
  exacts [rfl, asked_congr fun q hq => h q (P.mem_askedB.2 (.inl ⟨i, List.mem_range.1 hi, turn, hq⟩))]

/-- **Cut and paste.** -/
theorem transcript_paste (same : (P.withOracle O₁).transcript a b' = (P.withOracle O₂).transcript a' b)
    (hA : ∀ q ∈ P.askedA O₁ a b', O q = O₁ q) (hB : ∀ q ∈ P.askedB O₂ a' b, O q = O₂ q) :
    (P.withOracle O).transcript a b = (P.withOracle O₁).transcript a b' := by
  suffices ∀ i ≤ P.messages, (P.withOracle O).history a b i = (P.withOracle O₁).history a b' i from this _ le_rfl
  have earlier {i} (le : i ≤ P.messages) := Protocol.history_eq_of_le (j := P.messages) same le
  intro i le
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih (Nat.le_of_succ_le le)
    by_cases turn : i % 2 = 0
    · rw [history_succ, history_succ, ite_eq_left turn, ite_eq_left turn, ih,
        run_congr fun q hq => hA q (P.mem_askedA.2 (.inl ⟨i, le, turn, hq⟩))]
    · rw [earlier le, history_succ, history_succ, ite_eq_right turn, ite_eq_right turn, ih, earlier (Nat.le_of_succ_le le),
        run_congr fun q hq => hB q (P.mem_askedB.2 (.inl ⟨i, le, turn, hq⟩))]

/-- Parties who ask no queries have no secret from an eavesdropper who asks none. -/
theorem exists_eavesdropper_of_no_queries {world : Law (Q → R)} (h : P.Budget world 0 0) :
    ∃ E : List M → QueryAlg Q R K, (∀ t, (E t).AtMost 0) ∧ 1 - P.error world ≤ P.success world E := by
  obtain ⟨O₁, h₁⟩ := world.support_nonempty
  obtain ⟨E, wins⟩ := (P.withOracle O₁).exists_eavesdropper
  have key O a (ha : a ∈ P.secretA.support) b (hb : b ∈ P.secretB.support) :
      (P.withOracle O).transcript a b = (P.withOracle O₁).transcript a b ∧
      (P.keyA a ((P.withOracle O).transcript a b)).run O = (P.keyA a ((P.withOracle O₁).transcript a b)).run O₁ ∧
      (P.keyB b ((P.withOracle O).transcript a b)).run O = (P.keyB b ((P.withOracle O₁).transcript a b)).run O₁ := by
    obtain ⟨noA, noB⟩ : P.askedA O₁ a b = [] ∧ P.askedB O₁ a b = [] := by simpa using h O₁ h₁ a ha b hb
    have same := P.transcript_paste (O := O) (O₁ := O₁) (a := a) (b := b) rfl (by simp [noA]) (by simp [noB])
    exact ⟨same, (P.viewA_congr same (by simp [noA])).2, (P.viewB_congr same (by simp [noB])).2⟩
  refine ⟨fun t => .ret (E t), fun _ => atMost_ret _, ?_⟩
  rw [error, world.ex_congr (φ := fun O => (P.withOracle O).error) (ψ := fun _ => (P.withOracle O₁).error)
    fun O => P.secretA.ex_congr_support fun a ha =>
    P.secretB.pr_congr_support fun b hb => (congrArg₂ Ne (key O a ha b hb).2.1 (key O a ha b hb).2.2).to_iff, Law.ex_const]
  exact world.const_le_ex fun O => wins.trans_eq (P.secretA.ex_congr_support fun a ha => P.secretB.pr_congr_support
    fun b hb => (congrArg₂ (E · = ·) (key O a ha b hb).1 (key O a ha b hb).2.1).symm.to_iff)

end OracleProtocol
end Cryptography
