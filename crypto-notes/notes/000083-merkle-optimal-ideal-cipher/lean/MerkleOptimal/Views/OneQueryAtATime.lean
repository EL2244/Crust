import MerkleOptimal.Background.Protocols
import MerkleOptimal.Views.Phases

/-!
# Every protocol can be run one query at a time

A protocol with `ℓ` messages has `ℓ + 2` phases: one for each message, and one for each party's queries before its
output. Cutting them into steps changes neither the secrets nor what Eve sees. So it is enough to attack protocols in
steps.
-/

noncomputable section
namespace MerkleOptimal
open Finset Cryptography

/-- A law on any type is the image of a law on a finite type. -/
theorem exists_finite_coins {α : Type} (μ : Law α) :
    ∃ (C : Type) (_ : Fintype C) (ρ : Law C) (f : C → α), ρ.map f = μ :=
  let ⟨C, finite, p, f, nonneg, total, same⟩ := μ.isAverage
  ⟨C, finite, .ofMass p nonneg total, f, Law.ext' fun φ => (same φ).symm⟩

theorem pi_party {C : Type} (μ : Party → Law C) :
    (μ .alice).prod (μ .bob) = (Law.pi μ).map fun r => (r .alice, r .bob) :=
  Law.eq_map_of_mass_equiv ⟨fun r : Party → C => (r .alice, r .bob), fun p i => i.casesOn p.1 p.2,
    fun _ => funext fun i => by cases i <;> rfl, fun _ => rfl⟩ fun r => by
      rw [Law.mass_prod, Law.mass_pi, Party.alice.prod_eq]
      rfl

variable {Q E A B C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]

section
variable (O : Oracle Q E) (P : OracleProtocol Q E A B M K) {QA QB : ℕ} (hA : 1 ≤ QA) (hB : 1 ≤ QB)
  (ρ : Law C) (f : C → A × B)

/-- The phases of a protocol. Each party draws coins `c` from `ρ`, and uses its own half of `f c`. -/
def phased : Phased O C M K :=
  let output (i : Party) (c : C) := if i = .alice then P.keyA (f c).1 else P.keyB (f c).2
  let say (i : Party) (c : C) := if i = .alice then P.sayA (f c).1 else P.sayB (f c).2
  { coins := fun _ => ρ
    budget := fun i => if i = .alice then QA else QB
    budget_pos := fun i => by cases i <;> assumption
    phases := P.messages + 2
    task := fun p c t =>
      if p < P.messages then (say (speaker p) c t).map some else (output (speaker p) c t).map fun _ => none
    output := output }

variable {O P hA hB ρ f}

/-- The session of the original protocol with the same coins and the same oracle. -/
def sessionOf (e : (phased O P hA hB ρ f).stepwise.Execution) : Session P :=
  ⟨e.table.entry, (f (e.coins .alice)).1, (f (e.coins .bob)).2⟩

theorem law_sessionOf (coins : ρ.map f = P.secretA.prod P.secretB) :
    (phased O P hA hB ρ f).stepwise.law.map sessionOf = sessions P O.world := by
  rw [sessions, ← P.secretA.prod_map_fst P.secretB, ← coins, ← P.secretA.prod_map_snd P.secretB, ← coins]
  refine Law.ext' fun φ => (Law.ex_comm (Law.pi fun _ : Party => ρ) O.law _).trans (O.law.ex_congr fun h => ?_)
  exact congrArg (·.ex fun r => φ ⟨h.entry, (f r.1).1, (f r.2).2⟩) (pi_party fun _ => ρ).symm

/-- If the parties keep to their bounds, the steps give the same messages and the same secrets. -/
theorem steps_eq_session (e : (phased O P hA hB ρ f).stepwise.Execution) {s : Session P} (hs : s = sessionOf e)
    (fewA : #s.askedA.toFinset ≤ QA) (fewB : #s.askedB.toFinset ≤ QB) :
    (∀ t, e.messages t = (phased O P hA hB ρ f).pad s.transcript t) ∧
      e.secret .alice = s.keyA ∧ e.secret .bob = s.keyB := by
  have oracle : e.table.entry = s.oracle := hs ▸ rfl
  have coinsA : (f (e.coins .alice)).1 = s.coinsA := hs ▸ rfl
  have coinsB : (f (e.coins .bob)).2 = s.coinsB := hs ▸ rfl
  have whole {p : ℕ} (le : P.messages ≤ p) := List.take_of_length_le (s.length_transcript.trans_le le)
  have runs : Phased.Runs e s.transcript fun i => (if i = .alice then s.askedA else s.askedB).toFinset := by
    refine ⟨fun p => ?_, fun p q => ?_, fun i => by cases i <;> assumption⟩ <;> rw [oracle, Phased.taskIn]
    · obtain lt | le := lt_or_ge p P.messages
      · rw [← List.getElem?_take_of_lt p.lt_add_one, s.take_transcript lt, s.take_transcript lt.le, P.history_succ]
        by_cases even : p % 2 = 0 <;> simp [phased, speaker, lt, even, coinsA, coinsB]
      · simp [phased, le.not_gt, s.length_transcript]
    · obtain lt | le := lt_or_ge p P.messages <;> by_cases even : p % 2 = 0
      · simpa [phased, speaker, lt, even, coinsA] using s.asked_sayA (q := q) lt even
      · simpa [phased, speaker, lt, even, coinsB] using s.asked_sayB (q := q) lt even
      · simpa [phased, speaker, le.not_gt, even, coinsA, whole le] using s.asked_keyA (q := q)
      · simpa [phased, speaker, le.not_gt, even, coinsB, whole le] using s.asked_keyB (q := q)
  -- A party has asked the queries for its output in one of the last two phases.
  have secret (i : Party) :
      e.secret i = ((phased O P hA hB ρ f).output i (e.coins i) s.transcript).run e.table.entry := by
    obtain ⟨p, le, lt, rfl⟩ : ∃ p, P.messages ≤ p ∧ p < P.messages + 2 ∧ speaker p = i := by
      cases i
      exacts [⟨P.messages + P.messages % 2, by omega, by omega, ite_eq_left (by omega)⟩,
        ⟨P.messages + (P.messages + 1) % 2, by omega, by omega, ite_eq_right (by omega)⟩]
    have messages : (e.messages (phased O P hA hB ρ f).stepwise.T).reduceOption = s.transcript := by
      rw [(runs.follows _).messages, Phased.reduceOption_pad]
      exact whole ((P.messages.le_add_right 2).trans (Nat.mul_div_cancel_left _ (Nat.add_one_pos _)).ge)
    refine messages ▸ QueryAlg.run_congr fun q hq => O.lookup_eq (e.knows_subset _ _) (runs.done lt q ?_)
    rw [messages] at hq
    rw [Phased.taskIn]
    simpa [phased, le.not_gt, whole le] using hq
  exact ⟨fun t => (runs.follows t).messages, by rw [secret, hs]; rfl, by rw [secret, hs]; rfl⟩

end

variable {O : Oracle Q E} {QA QB : ℕ} {γ n : ℝ}

/-- **One query at a time.** Every protocol has a version in steps, and an eavesdropper on that version has the same
loss against the protocol itself, once she pads its transcript with empty messages. -/
theorem one_query_at_a_time (P : OracleProtocol Q E A B M K) (hA : 1 ≤ QA) (hB : 1 ≤ QB)
    (budget : P.Budget O.world QA QB) :
    ∃ (C : Type) (_ : Fintype C) (S : Stepwise O C (Option M) K) (pad : List M → List (Option M)),
      S.budget .alice = QA ∧ S.budget .bob = QB ∧ ∀ eve, loss P O.world (fun t => eve (pad t)) = S.loss eve := by
  obtain ⟨C, finite, ρ, f, coins⟩ := exists_finite_coins (P.secretA.prod P.secretB)
  let Ph := phased O P hA hB ρ f
  have law : Ph.stepwise.law.map sessionOf = _ := law_sessionOf coins
  have same e (he : e ∈ Ph.stepwise.law.support) : (∀ t, e.messages t = Ph.pad (sessionOf e).transcript t) ∧
      e.secret .alice = (sessionOf e).keyA ∧ e.secret .bob = (sessionOf e).keyB := by
    have possible : sessionOf e ∈ (sessions P O.world).support := law ▸ Law.mem_support_map.2 ⟨e, he, rfl⟩
    simp only [sessions, Law.mem_support_bind, Law.mem_support_map] at possible
    obtain ⟨h, hh, a, ha, b, hb, hs⟩ := possible
    obtain ⟨fewA, fewB⟩ := budget h hh a ha b hb
    exact hs ▸ steps_eq_session e hs (by unfold Session.askedA; convert fewA) (by unfold Session.askedB; convert fewB)
  refine ⟨C, finite, Ph.stepwise, (Ph.pad · Ph.stepwise.T), rfl, rfl, fun eve => ?_⟩
  rw [loss_eq, ← law, Law.pr_map, Law.pr_map]
  refine congrArg₂ _ (Law.pr_congr_support _ fun e he => ?_) (Law.pr_congr_support _ fun e he => ?_)
  · rw [(same e he).2.1, (same e he).2.2]
  · rw [(same e he).1, (same e he).2.2]
    rfl

/-- To break every protocol, it is enough to break every protocol in steps. -/
theorem allBroken_of_stepwise (hA : 1 ≤ QA) (hB : 1 ≤ QB)
    (h : ∀ {C M K : Type} [Fintype C] (S : Stepwise O C M K), S.pairs = QA * QB → S.Broken γ n) :
    AllBroken O.world QA QB γ n := by
  intro A B M K P budget
  obtain ⟨C, _, S, pad, rfl, rfl, same⟩ := one_query_at_a_time P hA hB budget
  obtain ⟨eve, few, wins⟩ := h S (S.pairs_eq .alice)
  refine broken_of_length_le (fun t => eve (pad t)) (fun _ possible t => ?_) ((same _).trans_le wins)
  obtain ⟨table, -, rfl⟩ := Law.mem_support_map.1 possible
  exact few (pad t) table

/-- The same for attacks in batches. -/
theorem allBrokenInBatches_of_stepwise {b : ℝ} (hA : 1 ≤ QA) (hB : 1 ≤ QB)
    (h : ∀ {C M K : Type} [Fintype C] (S : Stepwise O C M K), S.budget .alice = QA → S.budget .bob = QB →
      S.BrokenInBatches γ b n) : AllBrokenInBatches O.world QA QB γ b n := by
  intro A B M K P budget
  obtain ⟨C, _, S, pad, budgetA, budgetB, same⟩ := one_query_at_a_time P hA hB budget
  obtain ⟨eve, few, wins⟩ := h S budgetA budgetB
  exact ⟨fun t => eve (pad t), fun t => few (pad t), (same _).trans_le wins⟩

end MerkleOptimal
