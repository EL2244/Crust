import KeysThatCompose.Background.RandomCircuits
import KeysThatCompose.Walk.Realization
import KeysThatCompose.Walk.Strategies

/-!
# The parties of one run

Bob's secret is his strategy and his coins for every round. Alice's is her bit and her coins. Each message is a request
or a reply, and depends only on the sender's secret, the round, and the message before it.
-/

noncomputable section
namespace KeysThatCompose.Staircase
open Complexity Cryptography Function Walk

section
variable {P K A Q R : Type} (St : Staircase P K A Q R) {m : ℕ}

/-- The round to which message number `i` belongs. -/
def roundOf (m i : ℕ) : Fin (m + 1) := ⟨min (i / 2) m, by omega⟩

/-- Message number `i` of a transcript. -/
def message (t : Fin (m + 1) → Q × R) (i : ℕ) : Option Q × Option R :=
  if i % 2 = 0 then (some (t (roundOf m i)).1, none) else (none, some (t (roundOf m i)).2)

/-- Bob's request in round `i`, given the reply in the round before. -/
def request (s : Strategy m) (k : Fin (m + 1) → K) (i : Fin (m + 1)) (previous : Option R) : Q :=
  previous.elim (St.ask i (k i)) fun r => s.relayAfter.elim (St.ask i (k i)) fun j =>
    if i = j.succ then St.relay j (k j.castSucc) r (k j.succ) else St.ask i (k i)

/-- One run. Bob outputs his guess, and Alice her bit. -/
@[reducible] def protocol (m : ℕ) :
    Protocol (Strategy m × (Fin (m + 1) → K)) (F2 × (Fin (m + 1) → A)) (Option Q × Option R) F2 where
  secretA := (unif (Strategy m)).bind fun s => St.plan.bind fun p =>
    (Law.pi fun i : Fin (m + 1) => if i.val ≤ s.depth then St.real p i else St.dummy i).map fun k => (s, k)
  secretB := (unif F2).bind fun a => (Law.pi fun i : Fin (m + 1) => St.choices i a).map fun c => (a, c)
  messages := 2 * m + 2
  sayA bob t := (some (St.request bob.1 bob.2 (roundOf m t.length) (t.getLast?.bind (·.2))), none)
  sayB alice t := (none, (t.getLast?.bind (·.1)).map (St.reply (roundOf m t.length) (alice.2 (roundOf m t.length)) ·))
  keyA bob t := bob.1.elim ((t.getLast?.bind (·.2)).elim 0 (St.read (bob.2 (Fin.last m)) ·)) fun face => face.2.1
  keyB alice _ := alice.1

/-! ## The parties produce the transcript of Bob's strategy -/

section
variable (s : Strategy m) (ω : Fin (m + 1) → K × A)

theorem transcript_reply (i : Fin (m + 1)) : (St.transcript s ω i).2 = St.reply i (ω i).2 (St.transcript s ω i).1 := by
  unfold transcript
  rcases s.relayAfter with _ | j
  · rfl
  · rcases eq_or_ne i j.succ with rfl | ne <;> simp [withRelay, asPlanned, *]

theorem transcript_zero : (St.transcript s ω 0).1 = St.request s (fun i => (ω i).1) 0 none := by
  unfold transcript
  rcases s.relayAfter with _ | j
  · rfl
  · simp [withRelay, asPlanned, request, j.succ_ne_zero.symm]

theorem transcript_succ (i : Fin m) : (St.transcript s ω i.succ).1 =
    St.request s (fun i => (ω i).1) i.succ (some (St.transcript s ω i.castSucc).2) := by
  unfold transcript request
  rcases s.relayAfter with _ | j
  · rfl
  · rcases eq_or_ne i j with rfl | ne <;> simp [withRelay, asPlanned, Fin.castSucc_lt_succ.ne, *]

end

theorem next_eq_message (bob : Strategy m × (Fin (m + 1) → K)) (alice : F2 × (Fin (m + 1) → A)) {i : ℕ}
    (hi : i < 2 * m + 2) : (St.protocol m).next bob alice ((St.protocol m).history bob alice i) =
      message (St.transcript bob.1 fun i => (bob.2 i, alice.2 i)) i := by
  induction i with
  | zero =>
    have first : roundOf m 0 = 0 := by simp [roundOf]
    simp [Protocol.next, Protocol.history, message, first, transcript_zero]
  | succ i ih =>
    rw [Protocol.history, ih (by omega), Protocol.next]
    simp only [List.length_append, Protocol.history_length, List.length_singleton, List.getLast?_concat, message]
    rcases Nat.mod_two_eq_zero_or_one i with parity | parity
    · -- Alice replies.
      have same : roundOf m (i + 1) = roundOf m i := Fin.ext (by simp only [roundOf]; omega)
      simp [parity, show (i + 1) % 2 = 1 by omega, same, transcript_reply]
    · -- Bob opens the next round.
      obtain ⟨j, before, after⟩ : ∃ j : Fin m, roundOf m i = j.castSucc ∧ roundOf m (i + 1) = j.succ :=
        ⟨⟨i / 2, by omega⟩, Fin.ext (by simp [roundOf]; omega), Fin.ext (by simp [roundOf]; omega)⟩
      simp [parity, show (i + 1) % 2 = 0 by omega, before, after, transcript_succ]

theorem outcome_protocol : (St.protocol m).outcome = (St.run m).map fun r => (fun i => message r.1 i.val, r.2) := by
  have view (bob alice) : (St.protocol m).view bob alice =
      fun i => message (St.transcript bob.1 fun i => (bob.2 i, alice.2 i)) i.val :=
    funext fun i => St.next_eq_message bob alice i.2
  have guess (bob alice) : (St.protocol m).keyA bob ((St.protocol m).transcript bob alice) =
      St.guess bob.1 fun i => (bob.2 i, alice.2 i) := by
    have last : roundOf m (2 * m + 1) = Fin.last m := Fin.ext (by simp [roundOf]; omega)
    rw [Protocol.transcript, Protocol.history, St.next_eq_message bob alice (Nat.lt_succ_self _)]
    rcases bob with ⟨_ | face, k⟩
    · simp [message, last]
      rfl
    · rfl
  refine Law.ext' fun φ => ?_
  rw [Protocol.outcome]
  simp only [↓view, ↓guess]
  unfold run coins roundCoins
  simp only [Law.pi_prod, Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_comm _ (unif F2)]

theorem isProj_message [Bits Q] [Bits R] (i : ℕ) : IsProj fun t : Fin (m + 1) → Q × R => message t i := by
  have present {Y : Type} [Bits Y] : IsProj (some : Y → Option Y)
    | .inl _ => const_mem_inputs 1
    | .inr j => bit_mem_inputs j
  exact .ite _ ((present.comp (by fun_prop)).prodMk (.const _)) ((IsProj.const _).prodMk (present.comp (by fun_prop)))

end

/-! ## Running time -/

section
variable {α : Type} {e : α → Tree} {P K A Q R : α → Type} [∀ a, Coded (P a)] [∀ a, Coded (K a)] [∀ a, Coded (A a)]
  [∀ a, Coded (Q a)] [∀ a, Coded (R a)] {St : ∀ a, Staircase (P a) (K a) (A a) (Q a) (R a)} {m : α → ℕ}

theorem efficient_protocol (h : PStaircase e St) (hm : PTime e m) : PProtocol e fun a => (St a).protocol (m a) := by
  obtain ⟨plan, real, dummy, ask, choices, reply, relay, read⟩ := h
  have die : PUniform e fun a => Strategy (m a) := puniform_of_listed (by ptime)
  constructor <;> dsimp only [request, roundOf, Strategy.depth, Strategy.relayAfter] <;> ptime

/-- Anyone can simulate a run. -/
theorem samplable_run (h : PStaircase e St) (hm : PTime e m) : PApprox e fun a => (St a).run (m a) := by
  obtain ⟨plan, real, dummy, ask, choices, reply, relay, read⟩ := h
  have die : PUniform e fun a => Strategy (m a) := puniform_of_listed (by ptime)
  unfold run coins roundCoins transcript guess reading withRelay asPlanned Strategy.depth Strategy.relayAfter
  ptime

end

/-- One run is an efficient protocol with two messages for each round. -/
def realization {W P K A Q R : ℕ → Type} [∀ n, Coded (W n)] [∀ n, Coded (P n)] [∀ n, Coded (K n)] [∀ n, Coded (A n)]
    [∀ n, Bits (Q n)] [∀ n, Coded (Q n)] [∀ n, Coded (Idx (Q n))] [∀ n, Bits (R n)] [∀ n, Coded (R n)]
    [∀ n, Coded (Idx (R n))] {St : ∀ n, W n → Staircase (P n) (K n) (A n) (Q n) (R n)} {m : ℕ → ℕ}
    (h : PStaircase (ext enc W) fun p => St p.1 p.2) (hm : PTime enc m) (hQ : PSpace enc Q) (hR : PSpace enc R) :
    Realization (fun n => 2 * m n + 2) fun n w => (St n w).run (m n) where
  zeroM _ := ⟨(none, none)⟩
  protocol n w := (St n w).protocol (m n)
  efficient := efficient_protocol h hm.weaken
  space := by ptime
  blank := PTime.none.pair .none
  count := by ptime
  messages _ _ := rfl
  layout _ := message
  wiring _ := isProj_message
  outcome n w := (St n w).outcome_protocol

end KeysThatCompose.Staircase
