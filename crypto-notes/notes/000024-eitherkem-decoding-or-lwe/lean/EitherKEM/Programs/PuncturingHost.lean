import EitherKEM.Programs.Host
import EitherKEM.Programs.PuncturingRun
import EitherKEM.Programs.Reversible
/-!
# The test answers and checks the attacker's queries

The attacker is the guest of the test. Beside her own wires she is given two for the status and two for the outcome of a
measured check, which she never touches. A classical query takes two subroutines, one to check it and one to answer it.
A query in superposition takes the same two routines as adders.
-/
noncomputable section
namespace EitherKEM
open Classical Sum Function ShannonKEM.KEM Shared.Quantum Punctured Reversible
open ShannonKEM (Bits)
open Complexity (Idx bit)
variable {I : QuantumInterface} {W Given In U Q X A B S : Type} [Wired S] {a b m n : ℕ} {c : Cost}

/-- The classical cost of one run of a solver's routine. -/
def Cost.classical (c : Cost) : ℕ := c.steps + 3 * hashGates * c.hashes

namespace Puncturing

/-! ## Costs -/

/-- The work is at most `a + b`, and at most `b` of it are quantum gates. -/
def Takes (l : List (Instruction I W Q)) (a b : ℕ) : Prop := work l ≤ a + b ∧ (l.map Instruction.gateCount).sum ≤ b

theorem Takes.append {l l' : List (Instruction I W Q)} (h : Takes l a b) (h' : Takes l' m n) :
    Takes (l ++ l') (a + m) (b + n) := by
  simp only [Takes, work_append, List.map_append, List.sum_append] at *
  omega

theorem Takes.mono {l : List (Instruction I W Q)} (h : Takes l a b) (le : a ≤ m ∧ b ≤ n) : Takes l m n := by
  unfold Takes at *
  omega

theorem takes_of_work {l : List (Instruction I W Q)} (h : work l ≤ n) : Takes l 0 n := by
  rw [Takes, work_eq] at *
  omega

theorem takes_steps {l : Steps randomFunction W} (h : stepsCost l ≤ c) :
    Takes (l.map (.classical (I := randomFunction) (Q := Q))) c.classical 0 := by
  refine Takes.mono (a := (stepsCost l).classical) ?_ ⟨Nat.add_le_add h.1 (Nat.mul_le_mul_left _ h.2.1), le_rfl⟩
  clear h
  induction l with
  | nil => exact ⟨Nat.zero_le _, le_rfl⟩
  | cons step l later =>
    have one : Takes [.classical (I := randomFunction) (Q := Q) step] step.cost 0 := ⟨le_rfl, le_rfl⟩
    refine (one.append later).mono ?_
    cases step <;> simp [stepsCost, Cost.classical, Cost.query, Step.cost, hashGates] <;> omega

/-! ## What the test can run -/

/-- With these tables in memory, classical steps of cost `n` compute `f` from any wires of the guest to any others. -/
def Callable (tables : List (Table (StateBit S))) (f : randomFunction.Oracles → S → Bits A → Bits B) (n : ℕ) : Prop :=
  ∀ (Given Q : Type) [Fintype Q] [DecidableEq Q] {V : Type} (query : A → V) (answer : B ↪ V),
    ∃ l : List (Instruction randomFunction (HostWire Given V S) Q), Takes l n 0 ∧
      ∀ R s st, Ready tables s st → ∃ st', Ready tables s st' ∧
        guestState st' = (guestState st).write answer (f R s ((guestState st).wires ∘ query)) ∧
        ∀ g rest ψ, mean R g (l ++ rest) st ψ = mean R g rest st' ψ

theorem _root_.EitherKEM.Routine.callable [Finite A] [Fintype B] {f : randomFunction.Oracles → S → Bits A → Bits B}
    (h : Routine randomFunction f c) : ∃ needed : List (Table (StateBit S)), (needed.map Table.size).sum ≤ c.stored ∧
      ∀ tables, needed ⊆ tables → Callable tables f (c.classical + 2 * Fintype.card B) := by
  obtain ⟨needed, size, subroutine⟩ := h.exists_subroutine
  refine ⟨needed, size, fun tables enough Given Q _ _ V query answer => ?_⟩
  obtain ⟨l, cost, runs⟩ := subroutine Given enough query answer
  refine ⟨_, (takes_steps cost).mono ?_, fun R s st ready =>
    ⟨_, (runs R s st ready).1, (runs R s st ready).2, fun _ _ _ => mean_steps ..⟩⟩
  simp [Cost.classical]
  omega

/-- With the spare qubits `X`, two of which it leaves alone, an adder computes `f` in superposition with work `n`. -/
def Superposable (X : Type) (f : randomFunction.Oracles → S → Bits A → Bits B) (n : ℕ) : Prop :=
  ∃ (Spare : Type) (_ : Fin 2 ⊕ Spare ↪ X) (δ : randomFunction.Oracles → Bits (Idx S) → Bits (A ⊕ Spare) → Bits B),
    Adds δ n ∧ ∀ R s x, δ R (fun j => bit j s) (x ⧺ 0) = f R s x

/-- The new status, from the old one and a string on which `v` gives the verdict. -/
def recording (v : randomFunction.Oracles → S → Bits A → Verdict) (R : randomFunction.Oracles) (s : S)
    (x : Bits (Fin 2 ⊕ A)) : Verdict := first (x ∘ inl) (v R s (x ∘ inr))

/-! ## The layout of the test -/

/-- The attacker's input and her other wires, the status, and the outcome of a measured check. -/
abbrev GuestWire (In U : Type) : Type := In ⊕ U ⊕ Fin 2 ⊕ Fin 2

def ownWire : In ⊕ U ↪ GuestWire In U := .sumMap (.refl _) .inl

def statusWire : Fin 2 ↪ GuestWire In U := Embedding.inl.trans (Embedding.inr.trans .inr)

def outcomeWire : Fin 2 ↪ GuestWire In U := Embedding.inr.trans (Embedding.inr.trans .inr)

theorem ownWire_ne (w : In ⊕ U) (j) : ownWire w ≠ inr (inr j) := by
  cases w
  exacts [inl_ne_inr, fun same => inl_ne_inr (inr.inj same)]

variable (Given In U Q X) in
/-- The instructions of the test. -/
abbrev Code (S : Type) [Wired S] : Type := List (Instruction randomFunction (HostWire Given (GuestWire In U) S) (Q ⊕ X))

/-- The attacker's place in the test, which has the further qubits `X`. -/
def placement : Placement (In ⊕ U) (HostWire Given (GuestWire In U) S) Q (Q ⊕ X) :=
  ⟨ownWire.trans guestWire, ⟨(0 :: ·), List.cons_injective⟩, .inl⟩

/-- A run of the test with the random function `R` and the state `s`. Its result is the second bit of the status. -/
def setting (tables : List (Table (StateBit S))) (R : randomFunction.Oracles) (s : S) :
    Setting randomFunction (In ⊕ U) (HostWire Given (GuestWire In U) S) Q (Q ⊕ X) where
  toPlacement := placement
  oracles := R
  result st := weight ((guestState st).wires ∘ statusWire)
  Status σ st := Ready tables s st ∧ (guestState st).wires ∘ statusWire = σ

/-- The attacker's part of the guest's state. -/
def own (g : State (GuestWire In U)) : State (In ⊕ U) := ⟨g.wires ∘ ownWire, g.memory⟩

theorem own_write (g : State (GuestWire In U)) (v : A → Fin 2 ⊕ Fin 2) (x : Bits A) :
    own (g.write (inr ∘ inr ∘ v) x) = own g :=
  congrArg (State.mk · _) (funext fun w => extend_outside (v := inr ∘ inr ∘ v) _ _ fun _ => (ownWire_ne w _).symm)

variable [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X] {tables : List (Table (StateBit S))}
  {O : randomFunction.Oracles → S → I.Oracles} {v : randomFunction.Oracles → S → Bits A → Verdict}

/-! ## Performing an instruction -/

/-- An instruction that is not a query costs what it did. -/
theorem takes_moved {W' Q Q' : Type} {p : Placement W W' Q Q'} {i : Instruction I W Q}
    {i' : Instruction randomFunction W' Q'} (same : moved p i = some i') : Takes [i'] (Count.steps i) i.gateCount := by
  rcases i with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> cases same <;>
    simp [Takes, Count.steps, Instruction.classicalCost, Instruction.gateCount, Step.cost, Placement.layer, comp_def]

/-- The attacker cannot disturb the test or its status. -/
theorem status_stable {Q X : Type} {R : randomFunction.Oracles} {s : S} (σ : Verdict)
    (st st' : State (HostWire Given (GuestWire In U) S))
    (status : (setting (Q := Q) (X := X) tables R s).Status σ st)
    (same : (setting (Q := Q) (X := X) tables R s).SameOutside st st') :
    (setting (Q := Q) (X := X) tables R s).Status σ st' :=
  ⟨status.1.stable (qubit := .refl Q) ⟨fun w other => same.1 w fun _ => other _, same.2⟩,
    (funext fun j => same.1 _ fun w wrong => ownWire_ne w (inl j) (guestWire.injective wrong)).trans status.2⟩

variable (Given Q X) in
theorem exists_answer {k : I.Kind} (answers : Callable tables (O · · k) n) (query : I.Query k → In ⊕ U)
    (answer : I.Answer k ↪ In ⊕ U) : ∃ l : Code Given In U Q X S, Takes l n 0 ∧
      ∀ R s, (setting tables R s).Performs l (O R s) (.classical (.ask k query answer)) := by
  obtain ⟨l, cost, runs⟩ := answers Given (Q ⊕ X) (ownWire ∘ query) (answer.trans ownWire)
  refine ⟨l, cost, fun R s σ rest K later st ψ status => ?_⟩
  obtain ⟨st', ready, written, same⟩ := runs R s st status.1
  have kept : (guestState st').wires ∘ statusWire = σ := by
    rw [written, ← status.2]
    exact funext fun j => extend_outside (v := answer.trans ownWire) _ _ fun _ => ownWire_ne _ (inl j)
  have answered : own (guestState st') = (Step.ask k query answer).run (O R s) (own (guestState st)) := by
    rw [written]
    exact congrArg (State.mk · _) (extend_comp_embedding ownWire answer _ _)
  exact (same ..).trans <| (later st' ψ ⟨ready, kept⟩).trans <|
    (congrArg (K · ψ) answered).trans (sum_one_outcome _).symm

variable (Given In U) in
theorem exists_superposed_answers (answers : Superposable X (O · · I.hash) m)
    (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) : ∃ l : Code Given In U Q X S, work l ≤ m * n ∧
      ∀ R s, (setting tables R s).Performs l (O R s) (.queries n registers) := by
  obtain ⟨Spare, spare, δ, adds, value⟩ := answers
  obtain ⟨l, cost, runs⟩ := adds.exists_layer (stateWire (Given := Given) (V := GuestWire In U) ∘ inl)
    (Embedding.inr.trans spare) registers
  refine ⟨l, cost, fun R s σ rest K later st ψ status => (runs ..).trans ?_⟩
  have controls : st.wires ∘ stateWire ∘ inl = fun j => bit j s := funext fun j => status.1.wires (inl j)
  rw [controls, show (fun x => δ (setting tables R s).oracles _ (x ⧺ 0)) = O R s I.hash from funext (value R s)]
  exact (later st _ status).trans (sum_one_outcome _).symm

/-! ## Checking a query -/

variable (Given Q X) in
/-- The test records the verdict on any of the guest's wires. -/
theorem exists_record (records : Callable tables (recording v) n) (source : A → GuestWire In U) :
    ∃ l : Code Given In U Q X S, Takes l n 0 ∧ ∀ R s σ st, (setting (Q := Q) (X := X) tables R s).Status σ st → ∃ st',
      ((setting (Q := Q) (X := X) tables R s).Status (first σ (v R s ((guestState st).wires ∘ source))) st' ∧
        own (guestState st') = own (guestState st)) ∧ ∀ g rest ψ, mean R g (l ++ rest) st ψ = mean R g rest st' ψ := by
  obtain ⟨l, cost, runs⟩ := records Given (Q ⊕ X) (statusWire ⧺ source) statusWire
  refine ⟨l, cost, ?_⟩
  rintro R s _ st ⟨ready, rfl⟩
  obtain ⟨st', ready', written, same⟩ := runs R s st ready
  refine ⟨st', ⟨⟨ready', ?_⟩, ?_⟩, same⟩ <;> rw [written]
  exacts [extend_comp statusWire.injective _ _, own_write _ inl _]

variable (Given Q X) in
theorem exists_classical_check (records : Callable tables (recording v) n) (query : A → In ⊕ U) :
    ∃ l : Code Given In U Q X S, Takes l n 0 ∧
      ∀ R s, (setting tables R s).Checks l fun g (_ : Bits Q) => v R s (g.wires ∘ query) := by
  obtain ⟨l, cost, runs⟩ := exists_record Given Q X records (ownWire ∘ query)
  exact ⟨l, cost, fun R s => Setting.checks_of_steps fun σ st status =>
    (runs R s σ st status).imp fun _ h => ⟨h.1, fun _ _ => h.2 ..⟩⟩

variable (Given In U) in
theorem exists_measured_check (decides : Superposable X v m) (records : Callable tables (recording fun _ _ o => o) n)
    (input : A ↪ Q) : ∃ l : Code Given In U Q X S, work l ≤ 2 * (m + 2) + n ∧
      ∀ R s, (setting tables R s).Checks l fun _ z => v R s (z ∘ input) := by
  obtain ⟨Spare, spare, δ, adds, value⟩ := decides
  obtain ⟨l, cost, measures⟩ := adds.exists_measurement (stateWire (Given := Given) (V := GuestWire In U) ∘ inl) spare
    (guestWire ∘ outcomeWire) (fun _ _ same => inl_ne_inr (inr.inj same)) input
  obtain ⟨l', cost', runs⟩ := exists_record Given Q X records (outcomeWire (In := In) (U := U))
  refine ⟨l ++ l', (work_append ..).trans_le (Nat.add_le_add cost cost'.1), fun R s =>
    Setting.checks_of_measurement fun σ st status => ?_⟩
  have controls : st.wires ∘ stateWire ∘ inl = fun j => bit j s := funext fun j => status.1.wires (inl j)
  have kept (o) : (guestState (st.write (guestWire ∘ outcomeWire) o)).wires ∘ statusWire = σ := by
    rw [guestState_write, ← status.2]
    exact funext fun j => extend_outside (v := outcomeWire) _ _ fun _ same => inr_ne_inl (inr.inj (inr.inj same))
  choose next recorded same using fun o => runs R s σ _ ⟨status.1.write outcomeWire o, kept o⟩
  refine ⟨next, fun o => ?_, fun rest ψ => ?_⟩
  · have holds : ((guestState st).write outcomeWire o).wires ∘ outcomeWire = o := extend_comp outcomeWire.injective _ _
    specialize recorded o
    rw [guestState_write, holds] at recorded
    exact ⟨recorded.1, recorded.2.trans (own_write _ inr o)⟩
  · rw [List.append_assoc]
    refine (measures R ..).trans (Finset.sum_congr rfl fun o _ => (same ..).trans ?_)
    simp only [controls, value]
    rfl

end Puncturing
end EitherKEM
