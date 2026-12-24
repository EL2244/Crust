import QuantumIdealCipher.Square.Memory
import QuantumIdealCipher.Chains.Presentations
import QuantumIdealCipher.Worlds.Soundness

/-! # What the proof needs to know about a simulator

Its memory has a table of round entries and a pool, and is otherwise idle between calls (`Storage`). On formal
variables, a call takes the ideal database for the distinguisher's old knowledge to the one for her new knowledge
(`Simulates`). Both the simulator for `q` queries and the universal simulator are of this kind. -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum Submodule
variable {net : Network} {s L n : ℕ} {C W R V : Type}

/-- Where a simulator with the registers `C`, `W` keeps its table and its pool. The rest of its control register has
values in `R`. -/
structure Storage (net : Network) (s L : ℕ) (C W R : Type) where
  control : C ≃ (Labels net.roundShape s × (Pool L → Bool)) × R
  /-- The values that the rest of the control register may have between calls. -/
  idle : Set R
  someIdle : idle
  register : Cells net.roundShape s ⊕ Pool L → W
  /-- The inverse of `register`. A word without a role is a work word. -/
  role : W → Option (Cells net.roundShape s ⊕ Pool L)
  role_eq : ∀ w k, role w = some k ↔ w = register k

/-- The point that a query asks about. -/
abbrev askedPoint {σ : Shape} (request : σ.Request) (x : σ.Port → V) : Point σ V :=
  ⟨request.1, request.2, fun a => x (.inl a)⟩

/-- The ideal database for `K` has at most `m` round entries and `m` cycles. -/
structure IdealFits [AddCommGroup V] [Module F2 V] (F : Oracle net.roundShape V) (K : Submodule F2 V) (m : ℕ) :
    Prop where
  rounds : (ideal F K).ncard ≤ m
  cycles : (cycles F (ideal F K)).ncard ≤ m

/-- A circuit for a simulator with `s` cells has costs of the orders in Lemma 13.2, with the constant `a`. -/
structure Cheap {σ : Shape} [Fintype C] [Fintype W] [DecidableEq W] (sim : OracleCircuit σ C W) (a s : ℕ) : Prop where
  queries : sim.queries ≤ a * s ^ 2
  cost : ∀ kind, sim.steps.cost kind ≤ (a * s ^ kind.degree : ℕ)

namespace Storage
variable (st : Storage net s L C W R)

@[simp] theorem role_register (k : Cells net.roundShape s ⊕ Pool L) : st.role (st.register k) = some k :=
  (st.role_eq _ _).2 rfl

/-- The simulator's registers between calls, with the table `T` and the pool at height `h`. Its port is blank. -/
def sketch [Zero V] (T : Table net.roundShape s V) (h : ℤ) (rest : R) :
    Sketch (net.cipherShape.Request × C) (net.cipherShape.Port ⊕ W) V :=
  ((default, st.control.symm ((T.1, Pool.flags L h), rest)),
    Sum.elim (fun _ => some 0) fun w => (st.role w).elim (some 0) (Sum.elim (fun c => some (T.2 c)) (Pool.words L h)))

/-- The simulator knows the words of its entries, and no others. -/
theorem namedSpan_sketch [AddCommGroup V] [Module F2 V] {T : Table net.roundShape s V} {A : Set (net.Round V)}
    (holds : T.Holds A) (h : ℤ) (rest : R) : namedSpan (st.sketch T h rest).2 = spanOf A := by
  rw [← Sketch.Shows.namedSpan ⟨T, holds, rfl⟩]
  have stored (c : Cells net.roundShape s) : T.2 c ∈ namedSpan T.sketch.2 := by
    by_cases spare : T.1.Spare c
    · exact (holds.word_eq_zero spare.1).symm ▸ zero_mem _
    · exact mem_namedSpan (i := c) (ite_eq_right spare)
  refine le_antisymm (namedSpan_le.2 ?_) (namedSpan_le.2 fun c v named => ?_)
  · rintro (_ | w) v named
    · exact Option.some.inj named ▸ zero_mem _
    rcases role : st.role w with _ | c | p <;> simp only [sketch, Sum.elim_inr, role] at named
    · exact Option.some.inj named ▸ zero_mem _
    · exact Option.some.inj named ▸ stored c
    · exact zeroOrFresh_zero.ite _ v named ▸ zero_mem _
  · refine mem_namedSpan (i := .inr (st.register (.inl c))) ?_
    simpa [sketch] using (Option.ite_none_left_eq_some.1 named).2

/-- The control values before the first call. They differ only in their dice. -/
def Starts (c : net.cipherShape.Request × C) : Prop :=
  c.1 = default ∧ (∀ i, (st.control c.2).1.1.1 i = none) ∧ (st.control c.2).1.2 = Pool.flags L 0 ∧
    (st.control c.2).2 ∈ st.idle

/-- The words that are fresh before the first call: those in the upper half of the pool. -/
def StartsFresh : net.cipherShape.Port ⊕ W → Prop :=
  Sum.elim (fun _ => False) fun w => (st.role w).elim False (Sum.elim (fun _ => False) fun p => 0 ≤ p.position)

variable [Fintype W] [DecidableEq W]

/-- The table is empty, and the dice and the upper half of the pool are in uniform superposition. -/
def start [Fintype C] (n : ℕ) : Ket (OwnRegisters net.cipherShape C W n) := evenOver (Cleared st.Starts st.StartsFresh)

theorem isState_start [Fintype C] : IsState (st.start n) :=
  isState_evenOver ⟨((default, st.control.symm ((noLabels, Pool.flags L 0), st.someIdle)), 0),
    by simp [Starts, noLabels], fun _ _ => rfl⟩

/-- The simulator is between calls. Its table holds `A`, and its pool has a height of at most `H`. -/
inductive Holds [Zero V] (A : Set (net.Round V)) (H : ℕ) :
    Sketch (net.cipherShape.Request × C) (net.cipherShape.Port ⊕ W) V → Prop
  | intro (T : Table net.roundShape s V) (h : ℤ) (rest : R) (holds : T.Holds A) (low : |h| ≤ H)
      (idle : rest ∈ st.idle) : Holds A H (st.sketch T h rest)

omit [Fintype W] [DecidableEq W] in
variable {st} in
theorem Holds.namedSpan_eq [AddCommGroup V] [Module F2 V] {A : Set (net.Round V)} {H : ℕ} {m} (h : st.Holds A H m) :
    namedSpan m.2 = spanOf A := by
  obtain ⟨T, height, rest, holds⟩ := h
  exact st.namedSpan_sketch holds height rest

/-- The circuit answers a request as the round functions do, and keeps the ideal database up to date. It need only do so
if the database with the queried entry fits in `m` cells. The height of the pool goes from at most `H` to at most `H'`.
This is what Lemma 12.19 of the paper says of its simulator. -/
structure Simulates (sim : OracleCircuit net.cipherShape C (net.roundShape.Port ⊕ W)) (request : net.roundShape.Request)
    (m H H' : ℕ) : Prop where
  moves : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K x before}, Generic F → K.FG →
    IdealFits F (F.learn (withWords K x) (askedPoint request x)) m → st.Holds (ideal F (withWords K x)) H before →
    ∃ after, st.Holds (ideal F (withWords K (F.reply request x))) H' after ∧
      sim.Moves F.cipher K (withCaller (fun i => some (x i)) before)
        (withCaller (fun i => some (F.reply request x i)) after)

end Storage
end QuantumIdealCipher
