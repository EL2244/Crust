import EitherKEM.Programs.Tables
import ShannonKEM.Quantum.Programs.Embedding
/-!
# A reduction as the host of an attacker

The attacker runs as a *guest* on some of the wires and memories of the reduction. The reduction first prepares its
state, stores its tables and hands the guest her input (`exists_setup`). From then on it is *ready*, whatever the guest
does, and can answer her by subroutines (`Routine.exists_subroutine`).
-/
noncomputable section
namespace EitherKEM
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (IsProj len)
variable {I : QuantumInterface} {Given V U In Q Q' ι κ S : Type} [Wired S] {c : Cost}

/-- The wires of the host: its input, the wires of the guest, its state, and wires for scratch work. -/
abbrev HostWire (Given V S : Type) [Wired S] : Type := Given ⊕ V ⊕ StateBit S ⊕ ℕ

def guestWire : V ↪ HostWire Given V S := Embedding.inl.trans .inr

def stateWire : StateBit S ↪ HostWire Given V S := Embedding.inl.trans (Embedding.inr.trans .inr)

def scratchWire : ℕ ↪ HostWire Given V S := Embedding.inr.trans (Embedding.inr.trans .inr)

@[simp] theorem guestWire_ne_stateWire (v : V) (i : StateBit S) : guestWire (Given := Given) v ≠ stateWire i :=
  fun same => inl_ne_inr (inr_injective same)

@[simp] theorem scratchWire_ne_guestWire (n : ℕ) (v : V) : scratchWire (Given := Given) (S := S) n ≠ guestWire v :=
  fun same => inr_ne_inl (inr_injective same)

@[simp] theorem scratchWire_ne_stateWire (n : ℕ) (i : StateBit S) :
    scratchWire (Given := Given) (V := V) n ≠ stateWire i := fun same => inr_ne_inl (inr_injective (inr_injective same))

/-- The place of the guest, if she gets the given qubits. The names of her memories start with 0. -/
def guest (qubit : Q ↪ Q') : Placement V (HostWire Given V S) Q Q' :=
  ⟨guestWire, ⟨(0 :: ·), fun _ _ same => (List.cons.inj same).2⟩, qubit⟩

/-- The guest's part of a classical state. -/
def guestState (st : State (HostWire Given V S)) : State V := ⟨st.wires ∘ guestWire, fun p => st.memory (0 :: p.1, p.2)⟩

theorem guestState_write (st : State (HostWire Given V S)) (v : ι → V) (x : Bits ι) :
    guestState (st.write (guestWire ∘ v) x) = (guestState st).write v x :=
  (guest (Embedding.refl Unit)).pull_write st v x

/-- The host has the state `s` on its wires, and the tables for this state in its memories. -/
structure Ready (tables : List (Table (StateBit S))) (s : S) (st : State (HostWire Given V S)) : Prop where
  wires : ∀ i, st.wires (stateWire i) = stateBits s i
  memory : ∀ k address, st.memory ([1, k], address) = memoryOf (stateBits s) tables ([1, k], address)

variable {tables : List (Table (StateBit S))} {s : S} {st st' : State (HostWire Given V S)}

/-- The guest cannot disturb the host. -/
theorem Ready.stable {qubit : Q ↪ Q'} (h : Ready tables s st) (same : (guest qubit).SameOutside st st') :
    Ready tables s st' :=
  ⟨fun i => (same.1 _ fun v => guestWire_ne_stateWire v i).trans (h.wires i),
    fun k address => (same.2 ([1, k], address) fun _ wrong => Nat.zero_ne_one (List.cons.inj wrong).1).trans
      (h.memory k address)⟩

theorem Ready.write (h : Ready tables s st) (v : ι → V) (x : Bits ι) : Ready tables s (st.write (guestWire ∘ v) x) :=
  h.stable ((guest (Embedding.refl Unit)).sameOutside_write st v x)

/-- **A subroutine** reads a string from wires of the guest, and writes the routine's answer on wires of the guest.
It needs some tables, and works if the host has stored at least these. -/
theorem Routine.exists_subroutine [Finite ι] [Fintype κ] {f : I.Oracles → S → Bits ι → Bits κ} (h : Routine I f c) :
    ∃ needed : List (Table (StateBit S)), (needed.map Table.size).sum ≤ c.stored ∧
      ∀ (Given : Type) {V : Type} {tables}, needed ⊆ tables → ∀ (query : ι → V) (answer : κ ↪ V),
      ∃ l : Steps I (HostWire Given V S), stepsCost l ≤ c + .gates (2 * Fintype.card κ) ∧
        ∀ O s st, Ready tables s st → Ready tables s (runSteps O l st) ∧
          guestState (runSteps O l st) = (guestState st).write answer (f O s ((guestState st).wires ∘ query)) := by
  obtain ⟨needed, size, steps⟩ := h.exists_steps
  refine ⟨needed, size, fun Given V tables enough query answer => ?_⟩
  -- The situations are all those in which the host is ready.
  let Ω := {ω : I.Oracles × S × State (HostWire Given V S) // Ready tables ω.2.1 ω.2.2}
  let a : Bench Ω (HostWire Given V S) := ⟨fun ω => ω.1.2.2, scratchWire⟩
  have usesGuest (v) : a.InUse (guestWire v) := (scratchWire_ne_guestWire · v)
  have usesState (i) : a.InUse (stateWire i) := (scratchWire_ne_stateWire · i)
  have state : Carries a.Has fun ω => ω.1.2.1 := carries_stateBits.2 fun i => ⟨_, usesState i, fun ω => ω.2.wires i⟩
  have stores : a.Stores needed fun ω => ω.1.2.1 := fun T mem =>
    have ⟨k, _, reads⟩ := exists_memory_of_mem (enough mem)
    ⟨[1, k], fun ω address => (ω.2.memory k address).trans (reads ..)⟩
  obtain ⟨b, leads, result⟩ := steps (fun ω : Ω => ω.1.1) (x := fun ω => (guestState ω.1.2.2).wires ∘ query)
    stores state (.string state.const fun i => ⟨_, usesGuest (query i), fun _ => rfl⟩)
  obtain ⟨l, cost, computes⟩ := leads.steps
  obtain ⟨l', cost', delivers⟩ := Bench.exists_deliver I result.apply (answer.trans guestWire) fun k =>
    (leads.wires (usesGuest (answer k))).1
  refine ⟨l ++ l', stepsCost_append_le cost cost', fun O s st ready => ?_⟩
  let ω : Ω := ⟨(O, s, st), ready⟩
  obtain ⟨st', run, memory, wires⟩ := delivers O ω
  replace memory : st'.memory = st.memory := memory.trans (leads.memory ω)
  have kept {w} (used : a.InUse w) : st'.wires w = st.wires w :=
    (wires (leads.wires used).1).trans ((leads.wires used).2 ω)
  have ready' : Ready tables s st' := ⟨fun i => (kept (usesState i)).trans (ready.wires i), memory ▸ ready.memory⟩
  have same : guestState st' = guestState st :=
    congrArg₂ State.mk (funext fun v => kept (usesGuest v)) (by rw [memory])
  rw [runSteps_append, show runSteps O l st = _ from computes ω, run]
  exact ⟨ready'.write answer _, (guestState_write st' answer _).trans (by rw [same])⟩

/-- **The setup** prepares the state from the host's input, stores any tables, and starts the guest. -/
theorem exists_setup [Finite Given] [Fintype In] (U : Type) {prepare : I.Oracles → Bits Given → S}
    {input : S → Bits In} (prepares : Routine I (fun O (_ : Unit) => prepare O) c) (noTables : c.stored = 0)
    (wired : IsProj input) (tables : List (Table (StateBit S))) :
    ∃ l : Steps I (HostWire Given (In ⊕ U) S),
      stepsCost l ≤ c + .gates ((tables.map Table.size).sum + 2 * len S + Fintype.card In + 6) ∧
      ∀ O y, Ready tables (prepare O y) (runSteps O l (.start y)) ∧
        guestState (runSteps O l (.start y)) = .start (input (prepare O y)) := by
  obtain ⟨none, size, steps⟩ := prepares.exists_steps
  let a : Bench (I.Oracles × Bits Given) (HostWire Given (In ⊕ U) S) := ⟨fun ω => .start ω.2, scratchWire⟩
  have stores : a.Stores none fun _ => () := fun T mem => ⟨[], fun _ _ => by
    obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
    cases T with
    | nil => rfl
    | cons => simp [Table.size, noTables] at size⟩
  obtain ⟨a', first, constants⟩ := a.exists_constants Prod.fst
  obtain ⟨b, second, state⟩ := steps Prod.fst (x := Prod.snd) (first.stores stores) ⟨constants, fun j => j.elim⟩
    (.string constants fun i => first.has ⟨inl i, fun _ => inr_ne_inl, fun _ => rfl⟩)
  have leads := first.trans second
  obtain ⟨name, named⟩ := exists_names wired
  obtain ⟨l₁, cost₁, computes⟩ := leads.steps
  obtain ⟨l₂, cost₂, delivers⟩ := Bench.exists_deliver I (carries_stateBits.1 state) stateWire fun i =>
    (leads.wires (scratchWire_ne_stateWire · i)).1
  obtain ⟨l₃, cost₃, stored⟩ := exists_store I (stateWire (Given := Given) (V := In ⊕ U)) tables
  obtain ⟨l₄, cost₄, copies⟩ := exists_copy I (fun i : In => stateWire (name ⟨i, ()⟩))
    (Embedding.inl.trans (guestWire (Given := Given) (V := In ⊕ U))) fun _ _ => guestWire_ne_stateWire _ _
  refine ⟨l₁ ++ l₂ ++ l₃ ++ l₄, ?_, fun O y => ?_⟩
  · refine (stepsCost_append_le (stepsCost_append_le (stepsCost_append_le cost₁ cost₂) cost₃) cost₄).trans ?_
    simp [Complexity.card_idx]
    omega
  obtain ⟨⟨wires, memory⟩, run, empty, kept⟩ := delivers O (O, y)
  obtain rfl : memory = fun _ => [] := empty.trans (leads.memory _)
  have held := extend_comp (stateWire (Given := Given) (V := In ⊕ U)).injective (stateBits (prepare O y)) wires
  let st : State (HostWire Given (In ⊕ U) S) :=
    ⟨extend stateWire (stateBits (prepare O y)) wires, memoryOf (stateBits (prepare O y)) tables⟩
  have ready : Ready tables (prepare O y) st := ⟨congrFun held, fun _ _ => rfl⟩
  have blank : guestState st = ⟨0, fun _ => []⟩ := by
    refine congrArg₂ State.mk (funext fun v => ?_) (funext fun _ => memoryOf_unused _ _ (by simp) _)
    obtain ⟨used, same⟩ := leads.wires (scratchWire_ne_guestWire · v)
    exact (extend_outside _ _ fun i => (guestWire_ne_stateWire v i).symm).trans ((kept used).trans (same _))
  rw [runSteps_append, runSteps_append, runSteps_append, show runSteps O l₁ (.start y) = _ from computes (O, y), run,
    show runSteps O l₃ (State.write _ _ _) = st from (stored O _).trans (by rw [held]), copies]
  refine ⟨ready.write inl _, (guestState_write st inl _).trans ?_⟩
  rw [blank]
  refine congrArg (State.mk · _) (funext fun | inl i => ?_ | inr _ => extend_outside _ _ fun _ => inl_ne_inr)
  exact (inl_injective.extend_apply _ _ i).trans ((ready.wires _).trans (congrFun (named _) ⟨i, ()⟩))

end EitherKEM
