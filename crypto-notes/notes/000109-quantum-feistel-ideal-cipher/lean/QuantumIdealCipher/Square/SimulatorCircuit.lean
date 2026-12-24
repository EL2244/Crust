import QuantumIdealCipher.Square.Storage
import QuantumIdealCipher.Simulator
import QuantumIdealCipher.Simulator.Cost

/-! # The simulator as a circuit

Any circuit that implements the simulator's program has what the proof needs (`Compiled.simulates`), at costs of the
orders in the paper (`Compiled.exists_within`). Its first words are the distinguisher's, and the others are its
memory. -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Shared.Quantum
set_option synthInstance.maxSize 2048
variable (net : Network) (s L : ℕ) (S : Type)

/-- The control register of the compiled simulator, with a scratch register `S`. -/
abbrev OwnControl : Type := Machine.Control (Control net s) L S

/-- Its words, without those of the query. -/
abbrev OwnWords : Type := (Cells net.roundShape s ⊕ Cells net.roundShape s ⊕ Work net s) ⊕ Pool L ⊕ Reg net s

instance decidableEqOwnControl [DecidableEq S] : DecidableEq (OwnControl net s L S) :=
  letI : DecidableEq (Labels net.roundShape s) := inferInstance
  letI : DecidableEq (Marks net s) := inferInstance
  letI : DecidableEq (Control net s) := inferInstance
  inferInstance

instance decidableEqOwnWords : DecidableEq (OwnWords net s L) :=
  letI : DecidableEq (Work net s) := inferInstance
  inferInstance

/-- Sets the distinguisher's words apart. -/
def callerApart : Placement (OwnControl net s L S) (Machine.Words (Reg net s) L) Unit Empty (OwnControl net s L S)
    (net.roundShape.Port ⊕ OwnWords net s L) := ⟨.prodPUnit _, (Equiv.sumEmpty _ _).trans (.sumAssoc _ _ _)⟩

variable {S}

/-- Between calls, the second table is empty, no mark is set, and the scratch register is blank. -/
def storage (blank : S) :
    Storage net s L (OwnControl net s L S) (OwnWords net s L) ((Labels net.roundShape s × Marks net s) × S) where
  control :=
    { toFun c := ((c.1.1.1, c.1.2), c.1.1.2, c.2)
      invFun c := (((c.1.1, c.2.1), c.1.2), c.2.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  idle := Set.range fun dice => (((fun _ => none, dice), none, fun _ => none, fun _ => false, fun _ => false), blank)
  someIdle := ⟨_, fun _ => 0, rfl⟩
  register := Sum.map .inl .inl
  role := Sum.elim (Sum.elim (some ∘ .inl) fun _ => none) (Sum.elim (some ∘ .inr) fun _ => none)
  role_eq := by rintro ((_ | _) | _ | _) (_ | _) <;> simp

/-- A circuit that implements the simulator, with tables of `s` cells and a pool of `L` uniform words. -/
structure Compiled : Type 1 where
  /-- The values of the scratch register that the compiler adds. -/
  {Scratch : Type}
  [fintype : Fintype Scratch]
  [decidableEq : DecidableEq Scratch]
  blank : Scratch
  circuit :
    CircuitFamily net.cipherShape (OwnControl net s L Scratch) (Machine.Words (Reg net s) L) net.roundShape.Request
  implemented : (simulator net s).Implemented blank circuit

namespace Compiled

attribute [instance] fintype decidableEq

variable {net s L} (sim : Compiled net s L)

/-- The circuit that answers a request, with the distinguisher's words set apart. -/
abbrev answer (request : net.roundShape.Request) :
    OracleCircuit net.cipherShape (OwnControl net s L sim.Scratch) (net.roundShape.Port ⊕ OwnWords net s L) :=
  (sim.circuit.given request).place (callerApart net s L sim.Scratch)

/-- The state of the simulator's memory before the first call. -/
abbrev start (n : ℕ) : Ket (OwnRegisters net.cipherShape (OwnControl net s L sim.Scratch) (OwnWords net s L) n) :=
  (storage net s L sim.blank).start n

/-- A resting state of the program is a query beside a memory between calls. -/
theorem join_state {V : Type} [AddCommGroup V] (port : net.roundShape.Port → V) (old dice height) :
    ((callerApart net s L sim.Scratch).withPort _).join
        (Machine.state net.cipherShape L sim.blank
          ({ port, old, new := ((fun _ => none, dice), 0) } : Memory net s V).state height, (), Empty.elim) =
      withCaller (fun i => some (port i)) ((storage net s L sim.blank).sketch old height
        (((fun _ => none, dice), none, fun _ => none, fun _ => false, fun _ => false), sim.blank)) := by
  refine Prod.ext rfl (funext ?_)
  rintro (_ | _ | (_ | _ | _ | _ | _ | _) | _ | _) <;> rfl

/-- **The circuit follows the simulator's rule**, as long as the pool has room for what it draws. -/
theorem simulates (request : net.roundShape.Request) {H H' : ℕ} (draws : H + (simulator net s).draws ≤ H')
    (room : H' ≤ L) : (storage net s L sim.blank).Simulates (sim.answer request) request s H H' := by
  constructor
  rintro V _ _ F K x _ generic fg fits ⟨old, height, _, holds, low, dice, rfl⟩
  obtain ⟨_, ⟨old', holds', new, empty, rfl⟩, runs⟩ := (simulator_takes generic fg rfl fits.rounds fits.cycles).1 _
    ⟨old, holds, ((fun _ => none, dice), 0), Table.holds_nothing fun _ => rfl, rfl⟩
  obtain ⟨dice', rfl⟩ := empty.exists_dice
  obtain ⟨δ, bounded, moves⟩ := sim.implemented.moves runs
  refine ⟨_, ⟨old', height + δ, _, holds', (abs_add_le _ _).trans (by omega), dice', rfl⟩, ?_⟩
  rw [← join_state, ← join_state]
  refine .place _ _ ?_
  rw [sup_eq_left.2 (namedSpan_le.2 nofun)]
  exact moves height (.inl (by omega))

/-- The circuit has costs of the orders in the paper, with the constant `a`. -/
structure Within (a : ℕ) : Prop where
  cheap : ∀ request, Cheap (sim.answer request) a s
  draws : (simulator net s).draws ≤ a * s ^ 2
  words : Fintype.card (OwnWords net s L) ≤ a * s ^ 2 + 2 * L

/-- The constant depends only on the number of rounds. -/
theorem exists_within (r : ℕ) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ {net s L} (sim : Compiled net s L), net.r = r → 1 ≤ s → sim.Within a := by
  obtain ⟨c, costs⟩ := simulator_cost r
  refine ⟨2 * c, fun a large net s L sim hr hs => ?_⟩
  obtain ⟨queries, draws, equality, uniformity, registers⟩ := costs net s hr hs
  have twice (k : ℕ) : 2 * (c * s ^ k) ≤ a * s ^ k := (mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ large)
  have square := twice 2
  refine ⟨fun request => ⟨?_, fun kind => ?_⟩, by omega, ?_⟩
  · rw [OracleCircuit.queries_place, CircuitFamily.queries_given, sim.implemented.queries]
    omega
  · rw [OracleCircuit.steps_place]
    refine (TestCircuit.cost_placeIf ..).trans ((sim.implemented.cost request kind).trans ?_)
    calc (simulator net s).cost kind ≤ c * s ^ kind.degree := by cases kind <;> assumption
      _ ≤ _ := by exact_mod_cast (Nat.le_mul_of_pos_left _ two_pos).trans (twice _)
  · simp only [Fintype.card_sum, Fintype.card_prod Bool (Fin L), Fintype.card_bool, Fintype.card_fin] at registers ⊢
    omega

end Compiled
end QuantumIdealCipher.Sim
