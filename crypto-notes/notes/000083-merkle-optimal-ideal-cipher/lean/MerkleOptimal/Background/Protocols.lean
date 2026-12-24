import Shared.Cryptography.Ideal.Protocols
import Shared.Cryptography.Ideal.Simulation
import Shared.Cryptography.PublicKey.Transcripts
import MerkleOptimal.Definitions

/-! # Simple properties of the definitions -/

noncomputable section
namespace MerkleOptimal
open Cryptography

variable {Q R A B M K α : Type} {world : Law (Q → R)} {QA QB : ℕ} {γ γ' b b' n n' : ℝ}

/-! ## Sessions -/

/-- A session of a protocol is given by the oracle and the parties' coins. -/
structure Session (P : OracleProtocol Q R A B M K) where
  oracle : Q → R
  coinsA : A
  coinsB : B

namespace Session
variable {P : OracleProtocol Q R A B M K} (s : Session P)

/-- The messages. -/
def transcript : List M := (P.withOracle s.oracle).transcript s.coinsA s.coinsB

/-- `s_A`. -/
def keyA : K := (P.keyA s.coinsA s.transcript).run s.oracle

/-- `s_B`. -/
def keyB : K := (P.keyB s.coinsB s.transcript).run s.oracle

/-- Alice's queries. -/
def askedA : List Q := P.askedA s.oracle s.coinsA s.coinsB

/-- Bob's queries. -/
def askedB : List Q := P.askedB s.oracle s.coinsA s.coinsB

theorem length_transcript : s.transcript.length = P.messages := Protocol.history_length _ _ _ _

theorem take_transcript {i : ℕ} (le : i ≤ P.messages) :
    s.transcript.take i = (P.withOracle s.oracle).history s.coinsA s.coinsB i := Protocol.history_take _ _ _ le

variable {i : ℕ} {q : Q}

theorem asked_sayA (lt : i < P.messages) (even : i % 2 = 0)
    (h : q ∈ (P.sayA s.coinsA (s.transcript.take i)).asked s.oracle) : q ∈ s.askedA :=
  P.mem_askedA.2 (.inl ⟨i, lt, even, s.take_transcript lt.le ▸ h⟩)

theorem asked_sayB (lt : i < P.messages) (odd : i % 2 ≠ 0)
    (h : q ∈ (P.sayB s.coinsB (s.transcript.take i)).asked s.oracle) : q ∈ s.askedB :=
  P.mem_askedB.2 (.inl ⟨i, lt, odd, s.take_transcript lt.le ▸ h⟩)

theorem asked_keyA (h : q ∈ (P.keyA s.coinsA s.transcript).asked s.oracle) : q ∈ s.askedA := P.mem_askedA.2 (.inr h)
theorem asked_keyB (h : q ∈ (P.keyB s.coinsB s.transcript).asked s.oracle) : q ∈ s.askedB := P.mem_askedB.2 (.inr h)

end Session

/-- The law of a session. -/
def sessions (P : OracleProtocol Q R A B M K) (world : Law (Q → R)) : Law (Session P) :=
  world.bind fun O => P.secretA.bind fun a => P.secretB.map fun b => ⟨O, a, b⟩

theorem error_eq (P : OracleProtocol Q R A B M K) :
    P.error world = (sessions P world).pr fun s => s.keyA ≠ s.keyB := rfl

/-- The loss is `Pr[s_A = s_B] - Pr[s_E = s_B]`. -/
theorem loss_eq (P : OracleProtocol Q R A B M K) (eve : List M → (Q → R) → K) :
    loss P world eve = ((sessions P world).pr fun s => s.keyA = s.keyB) -
      (sessions P world).pr fun s => eve s.transcript s.oracle = s.keyB := by
  rw [loss, error_eq, Law.pr_not, sub_sub_cancel]
  rfl

theorem loss_congr (P : OracleProtocol Q R A B M K) {eve eve' : List M → (Q → R) → K}
    (same : ∀ O ∈ world.support, ∀ t, eve t O = eve' t O) : loss P world eve = loss P world eve' :=
  congrArg (1 - P.error world - ·) (world.ex_congr_support fun O hO => by simp only [same O hO])

/-- The loss is linear in the law of the oracle. -/
theorem loss_bind (P : OracleProtocol Q R A B M K) (μ : Law α) (world : α → Law (Q → R)) (eve : List M → (Q → R) → K) :
    loss P (μ.bind world) eve = μ.ex fun a => loss P (world a) eve := by
  simp only [loss, OracleProtocol.error, Law.ex_bind, Law.ex_sub, Law.ex_const]

/-- The parties keep to their bounds if their queries come from short lists. -/
theorem budget_of_lists {P : OracleProtocol Q R A B M K}
    (h : ∀ O a b, ∃ lA lB : List Q, lA.length ≤ QA ∧ lB.length ≤ QB ∧ P.askedA O a b ⊆ lA ∧ P.askedB O a b ⊆ lB) :
    P.Budget world QA QB := by
  classical
  intro O _ a _ b _
  obtain ⟨lA, lB, shortA, shortB, subA, subB⟩ := h O a b
  have count {l l' : List Q} (sub : l ⊆ l') : l.toFinset.card ≤ l'.length :=
    (Finset.card_le_card fun _ mem => List.mem_toFinset.2 (sub (List.mem_toFinset.1 mem))).trans
      (List.toFinset_card_le l')
  exact ⟨(count subA).trans shortA, (count subB).trans shortB⟩

/-! ## Weakening -/

@[simp] theorem BatchAlg.atMost_ret (a : α) (b n : ℕ) : (ret a : BatchAlg Q R α).AtMost b n := by simp [AtMost]

theorem BatchAlg.AtMost.mono {A : BatchAlg Q R α} {b b' n n' : ℕ} (h : A.AtMost b n) (hb : b ≤ b') (hn : n ≤ n') :
    A.AtMost b' n' := by
  induction A generalizing b b' n n' with
  | ret a => exact atMost_ret a _ _
  | ask batch k ih =>
    match b, b', h with
    | b + 1, b' + 1, h => exact ⟨h.1.trans hn, fun answers => ih answers (h.2 answers) (by omega) (by omega)⟩

theorem Broken.mono {P : OracleProtocol Q R A B M K} (h : Broken P world γ n) (hγ : γ ≤ γ') (hn : n ≤ n') :
    Broken P world γ' n' :=
  h.imp fun _ ⟨few, wins⟩ => ⟨fun t => (few t).mono (Nat.floor_le_floor hn), wins.trans hγ⟩

theorem AllBroken.mono (h : AllBroken world QA QB γ n) (hn : n ≤ n') : AllBroken world QA QB γ n' :=
  fun A B M K P budget => (h A B M K P budget).mono le_rfl hn

theorem SomeUnbroken.mono (h : SomeUnbroken world QA QB γ' n') (hγ : γ ≤ γ') (hn : n ≤ n') :
    SomeUnbroken world QA QB γ n :=
  let ⟨A, B, M, P, budget, messages, error, safe⟩ := h
  ⟨A, B, M, P, budget, messages, error, fun broken => safe (broken.mono hγ hn)⟩

theorem AllBrokenInBatches.mono (h : AllBrokenInBatches world QA QB γ b n) (hγ : γ ≤ γ') (hb : b ≤ b') (hn : n ≤ n') :
    AllBrokenInBatches world QA QB γ' b' n' := fun A B M K P budget =>
  (h A B M K P budget).imp fun _ ⟨few, wins⟩ =>
    ⟨fun t => (few t).mono (Nat.floor_le_floor hb) (Nat.floor_le_floor hn), wins.trans hγ⟩

/-- It is enough that Eve keeps to her budget on the possible oracles, since she can be stopped when she reaches it. -/
theorem broken_of_length_le {P : OracleProtocol Q R A B M K} (eve : List M → QueryAlg Q R K)
    (few : ∀ O ∈ world.support, ∀ t, ((eve t).asked O).length ≤ n)
    (wins : loss P world (fun t O => (eve t).run O) ≤ γ) : Broken P world γ n := by
  obtain ⟨O₀⟩ := world.nonempty
  refine ⟨fun t => (eve t).cutOff (fun _ => 1) ((eve t).run O₀) ⌊n⌋₊, fun _ => QueryAlg.atMost_cutOff _ _ _, ?_⟩
  refine (loss_congr P fun O possible t => ?_).trans_le wins
  exact (QueryAlg.cutOff_of_le _ (by simpa using Nat.le_floor (few O possible t))).1

/-- Eve never needs more queries than there are. -/
theorem AllBroken.read_all [Fintype Q] (h : AllBroken world QA QB γ n) : AllBroken world QA QB γ (Fintype.card Q) := by
  intro A B M K P budget
  obtain ⟨eve, -, wins⟩ := h A B M K P budget
  obtain ⟨table, few, reads⟩ := HasQueries.pi fun q : Q => HasQueries.query (R := R) q
  exact ⟨fun t => table.map ((eve t).run ·), fun _ => by simpa using few.map _, by simpa [reads] using wins⟩

end MerkleOptimal
