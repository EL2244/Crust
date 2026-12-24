import QuantumOracleQueries.RandomOracle.BoundedError
import Shared.Complexity.Machines.Universal
import Shared.Complexity.PolyTime

/-!
# Oracle machines

There are uncountably many promise problems, but only countably many machines. So it is enough that each machine behaves as we
want for almost every oracle. On one input a machine reaches only the strings up to some length, so what it does there is an
event about a finite random table.
-/

noncomputable section
namespace QuantumOracleQueries
open Function Complexity Shared.Quantum

/-- A function that is computable in polynomial time is determined by the description of its machine. -/
instance countable_polyTime {α β : Type} [Coded α] [Coded β] : Countable {f : α → β // PolyTime f} := by
  have described (f : {f : α → β // PolyTime f}) :
      ∃ w : List Bool, ∀ a, ∃ t, (TuringMachine.ofString w).Outputs (encode a) (encode (f.1 a)) t := by
    obtain ⟨M, c, computes⟩ := f.2
    obtain ⟨d, hd⟩ := M.exists_description
    exact ⟨d ++ [], fun a => by rw [hd]; exact ⟨_, computes a⟩⟩
  choose description time computes using described
  exact Injective.countable (f := description) fun f g same =>
    Subtype.ext (funext fun a => encode_injective ((computes f a).unique (same ▸ computes g a)))

/-! ## Quantum machines -/

/-- There are countably many polynomial-time quantum oracle machines. -/
instance countable_quantumMachines : Countable {Q : QProgram ℕ (List Bool) fun _ => Bool // Q.IsPolyTime} :=
  Injective.countable (f := fun Q => (Subtype.mk _ Q.2.qubits, Subtype.mk _ Q.2.code, Subtype.mk _ Q.2.output)) <| by
    rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ same
    simpa [funext_iff] using same

/-- A quantum machine can be moved to other oracles if each of its instructions can. -/
theorem inBQPWith_of_translation {M M' : Type} [Coded M] [Coded M'] {O : M → QGate} {O' : M' → QGate} {A : Problem}
    (h : InBQPWith O A) (translate : (ℕ ⊕ M) × List ℕ → (ℕ ⊕ M') × List ℕ) (efficient : PolyTime translate)
    (faithful : ∀ n c, gateAt n ((translate c).1.elim numberedGate O') (translate c).2 = gateAt n (c.1.elim numberedGate O) c.2) :
    InBQPWith O' A := by
  obtain ⟨⟨qubits, code, output⟩, ⟨hqubits, hcode : PolyTime code, houtput⟩, correct⟩ := h
  have same (n : ℕ) (l : List ((ℕ ⊕ M) × List ℕ)) :
      codeOp (Sum.elim numberedGate O') n (l.map translate) = codeOp (Sum.elim numberedGate O) n l := by
    induction l with
    | nil => rfl
    | cons c l ih => exact congrArg₂ (· * ·) ih (faithful n c)
  have translated : PolyTime fun x => (code x).map translate := by polytime
  exact ⟨⟨qubits, fun x => (code x).map translate, output⟩, ⟨hqubits, translated, houtput⟩,
    by simpa only [QProgram.prob, same] using correct⟩

/-- A quantum machine may ignore its oracle. -/
theorem promiseBQP_subset_promiseBQPWith (O : Lang) : PromiseBQP ⊆ PromiseBQPWith O := fun _ h =>
  inBQPWith_of_translation h (fun c => (.inl (c.1.elim (fun k => k) fun _ => 0), c.2)) (by polytime) fun _ (.inl _, _) => rfl

/-! ## Probabilistic machines -/

/-- A probabilistic polynomial-time oracle machine tosses its coins, and then runs a deterministic test. -/
structure RandomizedMachine : Type where
  coins : List Bool → ℕ
  test : OracleAlgorithm (List Bool × List Bool) (List Bool) Bool Bool
  coins_polyTime : PolyTime coins
  test_polyTime : test.IsPolyTime

namespace RandomizedMachine

/-- There are countably many of these too. -/
instance : Countable RandomizedMachine :=
  Injective.countable (f := fun M => (Subtype.mk _ M.coins_polyTime, Subtype.mk _ M.test_polyTime.rounds,
      Subtype.mk _ M.test_polyTime.query, Subtype.mk _ M.test_polyTime.output)) <| by
    rintro ⟨_, ⟨_, _, _⟩, _, _⟩ ⟨_, ⟨_, _, _⟩, _, _⟩ same
    simpa [funext_iff] using same

variable (M : RandomizedMachine)

/-- The probability that the machine accepts `x`. -/
def acceptance (oracle : List Bool → Bool) (x : List Bool) : ℝ := coinProb (M.coins x) fun r => M.test.run oracle (x, r) = true

/-- On the input `x`, the machine does not notice if its queries are cut off after `L x` bits. -/
def StaysWithin (L : List Bool → ℕ) : Prop :=
  ∀ (oracle : List Bool → Bool) x r, r.length = M.coins x →
    M.test.run (fun w => oracle (w.take (L x))) (x, r) = M.test.run oracle (x, r)

/-- The queries have polynomial length. -/
theorem exists_staysWithin : ∃ L, PTime enc L ∧ M.StaysWithin L := by
  obtain ⟨c, short⟩ := M.test_polyTime.short
  have bound : PTime (ext enc fun x => {r : List Bool // r.length ≤ M.coins x}) fun p => (codeLength (p.1, p.2.1) + 1) ^ c := by
    ptime
  obtain ⟨b, hb, le_b⟩ := bound.pbound.exists_forall_le ((Bounded.const Bool).list M.coins_polyTime.ptime.pbound)
  obtain ⟨L, hL, le_L⟩ := hb.exists_ptime
  refine ⟨L, hL, fun oracle x r hr => congrArg (M.test.output (x, r)) ?_⟩
  suffices ∀ k ≤ M.test.rounds (x, r),
    M.test.answers (fun w => oracle (w.take (L x))) (x, r) k = M.test.answers oracle (x, r) k from this _ le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have fits := ((short (x, r) (M.test.answers oracle (x, r) k) (by simpa using hk)).trans (le_b ⟨x, r, hr.le⟩)).trans (le_L x)
    rw [codeLength_eq] at fits
    simp only [OracleAlgorithm.answers, ih (Nat.le_of_lt hk), List.take_of_length_le ((length_lt_size_enc _).le.trans fits)]

/-- Cutting off the queries leaves the acceptance probability unchanged. -/
theorem StaysWithin.acceptance_eq {M : RandomizedMachine} {L : List Bool → ℕ} (h : M.StaysWithin L)
    (oracle : List Bool → Bool) (x : List Bool) : M.acceptance (fun w => oracle (w.take (L x))) x = M.acceptance oracle x := by
  simp only [acceptance, coinProb_eq_pr, h oracle x _ List.length_ofFn]

end RandomizedMachine

/-- A problem in `PromiseBPP` relative to `O` is solved by one of these machines, with exponentially small error. -/
theorem exists_randomizedMachine {A : Problem} {O : Lang} (h : A ∈ PromiseBPPWith O) {t : List Bool → ℕ} (ht : PTime enc t) :
    ∃ M : RandomizedMachine, ∀ x, ErrsAtMost A (1 / 2 ^ t x) x (M.acceptance O.boolIndicator x) := by
  obtain ⟨test, coins, htest, hcoins, correct⟩ := (mem_promiseBPPWith.1 h).amplified ht
  obtain ⟨M, hM, run⟩ := OTime.exists_algorithm (x := fun p : Σ _ : List Bool, List Bool => (p.1, p.2)) (pIn_oracle.1 htest)
  refine ⟨⟨coins, M, hcoins.polyTime, hM⟩, fun x => ?_⟩
  simpa only [ErrsAtMost, RandomizedMachine.acceptance, fun r => run ⟨x, r⟩, decide_eq_true_eq] using correct x _ le_rfl

/-! ## The part of the oracle that a machine can reach -/

/-- The strings of at most `L` bits. -/
abbrev ShortString (L : ℕ) : Type := {w : List Bool // w.length ≤ L}

instance (L : ℕ) : Finite (ShortString L) := (List.finite_length_le Bool L).to_subtype

/-- A string, cut off after `L` bits. -/
def cutOff (L : ℕ) (w : List Bool) : ShortString L := ⟨w.take L, List.length_take_le L w⟩

@[ptime] theorem ptime_cutOff {α : Type} {e : α → Tree} {L : α → ℕ} {w : α → List Bool} (hL : PTime e L) (hw : PTime e w) :
    PTime e fun a => cutOff (L a) (w a) :=
  show PTime e fun a => (w a).take (L a) by ptime

/-- A table of answers to the short strings, as an oracle. -/
def oracleOfTable {L : ℕ} (table : ShortString L → Bool) (w : List Bool) : Bool := table (cutOff L w)

/-- The acceptance probability is a function of such a table, and so it is a random variable. -/
@[fun_prop] theorem RandomizedMachine.measurable_acceptance (M : RandomizedMachine) (x : List Bool) :
    Measurable fun oracle => M.acceptance oracle x := by
  obtain ⟨L, -, within⟩ := M.exists_staysWithin
  have table : Measurable fun (oracle : List Bool → Bool) (w : ShortString (L x)) => oracle w.1 := by fun_prop
  convert (measurable_of_finite fun table => M.acceptance (oracleOfTable table) x).comp table using 1
  exact funext fun oracle => (within.acceptance_eq oracle x).symm

end QuantumOracleQueries
