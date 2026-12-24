import ShannonKEM.Quantum.Programs.Resources
import ShannonKEM.Quantum.Watching.ProbedLayer
/-!
# Giving a program probes

We translate a program into one whose oracles return `n` more flags. The flags of a classical query go
to new wires, and those of a query in superposition go to probes. Some flags are then read, each with a
*verdict*. The first flag that is seen to be 1 sets a latch for its verdict, and later ones are ignored.
-/
noncomputable section
namespace ShannonKEM.KEM.Watching
open Classical Sum Function Shared.Quantum

/-- The new wires. -/
inductive Extra | flag (i : ℕ) | latch (verdict : Bool) | scratch

/-- The same queries, with other answers. -/
abbrev answering (I : QuantumInterface) (Answer : I.Kind → Type) : QuantumInterface := { I with Answer }

variable {I J : QuantumInterface} {Answer : I.Kind → Type} {In Out W Q : Type} {n : ℕ}

abbrev extra (x : Extra) : In ⊕ W ⊕ Extra := inr (inr x)

def oldWire : In ⊕ W ↪ In ⊕ W ⊕ Extra :=
  ⟨Sum.map id inl, by rintro (a | a) (b | b) <;> simp⟩

@[simp] theorem oldWire_ne (w : In ⊕ W) (x : Extra) : oldWire w ≠ extra x := by
  show Sum.map id inl w ≠ _
  cases w <;> simp

@[simp] theorem ne_oldWire (w : In ⊕ W) (x : Extra) : extra x ≠ oldWire w := (oldWire_ne w x).symm

/-- If wire `flag i` holds 1 and the other latch is not set, set the latch of the verdict. -/
def record (verdict : Bool) (i : ℕ) : List (Step J.toInterface (In ⊕ W ⊕ Extra)) :=
  [.gate (fun a b => if a = 1 ∧ b = 0 then 1 else 0)
      (extra (.flag i)) (extra (.latch !verdict)) (extra .scratch),
    .gate (fun a b => if a = 1 then 1 else b)
      (extra .scratch) (extra (.latch verdict)) (extra (.latch verdict))]

/-- Measure some probes, and record the outcomes. -/
def readout {m : ℕ} (qubits : Fin m → Q) (verdict : Bool) : List (Instruction J (In ⊕ W ⊕ Extra) Q) :=
  .measure m qubits (fun i => extra (.flag i)) ::
    ((List.range m).flatMap (record verdict)).map .classical

variable (ρ : Reflection) (e : ∀ k, Answer k ≃ I.Answer k ⊕ Fin n) (a₀ : I.Answer I.hash)
  (verdicts : List (Fin n × Bool))

/-- A classical query puts its flags on new wires. -/
def flaggedAnswer {k : I.Kind} (answer : I.Answer k ↪ In ⊕ W) : Answer k ↪ In ⊕ W ⊕ Extra :=
  ⟨fun a => (e k a).elim (fun a => oldWire (answer a)) fun i : Fin n => extra (.flag i), fun a b h =>
    (e k).injective (by
      revert h; dsimp only
      rcases e k a with a | i <;> rcases e k b with b | j <;>
        simp [oldWire.injective.eq_iff, answer.injective.eq_iff, Fin.ext_iff])⟩

def probing :
    Translation I (answering I Answer) (In ⊕ W) (In ⊕ W ⊕ Extra) Q (Q ⊕ Q × Fin n) where
  wire := oldWire
  qubit := oldQubit
  ask k query answer := .classical (.ask k (oldWire ∘ query) (flaggedAnswer e answer)) ::
    (verdicts.flatMap fun v => record v.2 v.1).map .classical
  queries m registers :=
    .gates _ (reflections_disjoint ρ a₀ registers) ::
    .queries m (probedRegisters (e I.hash) a₀ registers) ::
    .gates _ (reflections_disjoint ρ a₀ registers) ::
    verdicts.flatMap fun v => readout (fun i => inr (probe a₀ registers v.1 i)) v.2

/-- The translated program, with a new choice of output wires. -/
def probedProgram (E : QuantumProgram I In Out) (output : Out → In ⊕ E.Wire ⊕ Extra) :
    QuantumProgram (answering I Answer) In Out :=
  { Wire := E.Wire ⊕ Extra, Qubit := E.Qubit ⊕ E.Qubit × Fin n, output
    instructions := E.instructions.flatMap (probing ρ e a₀ verdicts).instruction }

/-- The state of the old program. -/
def oldState (s : State (In ⊕ W ⊕ Extra)) : State (In ⊕ W) := ⟨s.wires ∘ oldWire, s.memory⟩

theorem oldState_start (x : Bits In) : oldState (W := W) (.start x) = .start x := by
  simp only [oldState, State.start]
  congr 1; funext w; cases w <;> rfl

/-- What a classical query does: the old answer and the flags arrive, and the latches stay. -/
theorem run_flaggedAnswer (O : I.Oracles) (F : Fin n → I.QuerySet) (k : I.Kind)
    (query : I.Query k → In ⊕ W) (answer : I.Answer k ↪ In ⊕ W) (s : State (In ⊕ W ⊕ Extra)) :
    let s' := Step.run (I := (answering I Answer).toInterface) (fun k x => withFlags O F k x ∘ e k) s
      (.ask k (oldWire ∘ query) (flaggedAnswer e answer))
    oldState s' = (Step.ask k query answer).run O (oldState s) ∧
      (∀ i : Fin n, s'.wires (extra (.flag i)) = 1 ↔ F i k ((oldState s).wires ∘ query)) ∧
      ∀ v, s'.wires (extra (.latch v)) = s.wires (extra (.latch v)) := by
  have place (a) : flaggedAnswer e answer a =
    (e k a).elim (fun a => oldWire (answer a)) fun i : Fin n => extra (.flag i) := rfl
  have old (a) : oldWire (answer a) = flaggedAnswer e answer ((e k).symm (inl a)) := by
    rw [place, Equiv.apply_symm_apply]; rfl
  have new (i : Fin n) : extra (.flag i) = flaggedAnswer e answer ((e k).symm (inr i)) := by
    rw [place, Equiv.apply_symm_apply]; rfl
  have miss (w) (h : ∀ a, oldWire (answer a) ≠ w) (h' : ∀ i, extra (.flag i) ≠ w) (a) :
      flaggedAnswer e answer a ≠ w := by
    obtain ⟨a | i, rfl⟩ := (e k).symm.surjective a
    exacts [old a ▸ h a, new i ▸ h' i]
  simp only [Step.run, State.write, oldState]
  refine ⟨congrArg (State.mk · _) (funext fun w => ?_), fun i => ?_, fun v =>
    extend_outside _ _ (miss _ (by simp) (by simp))⟩
  · by_cases h : ∃ a, answer a = w
    · obtain ⟨a, rfl⟩ := h
      rw [comp_apply, old, (flaggedAnswer e answer).injective.extend_apply,
        answer.injective.extend_apply]
      simp [withFlags, comp_assoc]
    · rw [extend_outside _ _ (not_exists.1 h)]
      exact extend_outside _ _ (miss _ (fun a same => h ⟨a, oldWire.injective same⟩) (by simp))
  · rw [new, (flaggedAnswer e answer).injective.extend_apply]
    simp [withFlags, comp_assoc]

end ShannonKEM.KEM.Watching
