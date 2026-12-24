import EKEX.Processor.Banked
import EKEX.Cost.Counting
import Shared.Probability.Uniform

/-! # Processors can do something

Three small processors, with their exact behaviour: two ask for a session and read it from the memory, and one queries the hash function. We also
check that superpositions survive from step to step, and that a format can show every bit of a session. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
variable {S O : Type} [Fintype S] [DecidableEq S] [Fintype O]

/-- The wires of an access, those of a query, and four more. Number 0 stays zero, 1 asks for a session, 2 asks for a query, and 3 is spare. -/
abbrev DemoWire (k : ℕ) : Type := Port k ⊕ (Fin 1088 ⊕ Fin 1088) ⊕ Fin 4

/-- The common part. A session is one bit, which fills the cell at address 0. -/
@[reducible] def demo {k N : ℕ} (e : DemoWire k ↪ Fin N) (few : N ≤ 2 ^ 40) (output : DemoWire k) : Processor k Bool where
  wires := N
  few := few
  table _ _ := false
  port := Embedding.inl.trans e
  hash := Embedding.inl.trans (Embedding.inr.trans e)
  session := e (.inr (.inr 1))
  query := e (.inr (.inr 2))
  alice := e (.inr (.inr 0))
  start _ := e (.inr (.inr 0))
  stop := e (.inr (.inr 0))
  output := e output
  cells := 1
  format b _ := some fun _ => b
  room := by decide
  efficient := (HasCirc.table _).mono (by
    simp [len_fun, len_bool, show len (Option Cell) = len (Bool × Cell) from rfl, len_prod])

theorem exists_wires {k : ℕ} (short : k ≤ 260) : ∃ N ≤ 2 ^ 40, Nonempty (DemoWire k ↪ Fin N) :=
  ⟨2 ^ 12, by decide, Embedding.nonempty_of_card_le (by simp; omega)⟩

/-- A classical processor asks for Bob's key in its first step, reads the session in its second, and outputs what it found. -/
theorem reads_session : ∃ E : ClassicalProcessor 260 Bool, ∀ H shown, E.strategy 2 1 H shown = if shown 0 false then 1 else 0 := by
  obtain ⟨N, few, ⟨e⟩⟩ := exists_wires le_rfl
  refine ⟨⟨demo e few (.inl (.inr (.inr 0))), fun x w => decide (w = e (.inr (.inr 1))) && !x.1 w, (HasCirc.pi_const (s := 0 + 0 + 1) fun w =>
    .boolOp (fun b _ => decide (w = e (.inr (.inr 1))) && !b) ((IsProj.apply w).comp IsProj.id.fst).hasCirc (IsProj.const false).hasCirc).mono
      (by simpa using few)⟩, fun H shown => ?_⟩
  simp [ClassicalProcessor.strategy, ClassicalProcessor.run, Law.ex_const, Processor.timeLeft, Processor.queries, accessAt_eq, accessVia, work,
    show ∀ z v, setData (Embedding.inl.trans e) z v (e (.inl (.inr (.inr 0)))) = v 0 from fun z v => congrFun (dataOf_setData _ z v) 0,
    exchanges, addCells, dataOf, dataWires, addressOf.eq_unfold, Delivery.write, Delivery.cell, Processor.deliveries, comp_def]

/-- A query is answered if there are 2¹⁰ steps left for it, and not otherwise. -/
theorem makes_query : ∃ E : ClassicalProcessor 260 Bool, ∀ H shown,
    E.strategy 1024 0 H shown = (if H (fun _ => false) 0 then 1 else 0) ∧ E.strategy 1023 0 H shown = 0 := by
  obtain ⟨N, few, ⟨e⟩⟩ := exists_wires le_rfl
  refine ⟨⟨demo e few (.inr (.inl (.inr 0))), fun _ w => decide (w = e (.inr (.inr 2))), (IsProj.const _).hasCirc⟩, fun H shown => ?_⟩
  have answer (v : Block) (z : Fin N → Bool) : extend (fun i => e (.inr (.inl (.inr i)))) v z (e (.inr (.inl (.inr 0)))) = v 0 :=
    Injective.extend_apply (f := fun i => e (.inr (.inl (.inr i)))) (fun _ _ h => by simpa using h) v z 0
  have kept (s) (i) : (accessAt (Embedding.inl.trans e) s).1 (e (.inr i)) = s.1 (e (.inr i)) := extend_apply' _ _ _ (by simp)
  constructor <;> rw [ClassicalProcessor.strategy, ClassicalProcessor.run] <;>
    simp [Processor.timeLeft, Processor.queries, comp_def, ClassicalProcessor.run.eq_1, answer, kept, Law.ex_const]

theorem proj_ket (F : S → Prop) (s : S) [Decidable (F s)] : proj F *ᵥ ket s = if F s then ket s else 0 := by
  classical
  ext y; by_cases h : y = s <;> by_cases h' : F s <;> simp [proj_mulVec, ket_apply, h, h']

theorem measureThen_ket (outcome : S → O) (f : S → S) (s : S) (next : O → Ket S → ℝ) (zero : ∀ o, next o 0 = 0) :
    measureThen outcome f (ket s) next = next (outcome s) (ket (f s)) := by
  classical
  rw [measureThen, Fintype.sum_eq_single (outcome s) fun o ne => by rw [proj_ket, ite_eq_right ne.symm, mulVec_zero, zero],
    proj_ket, ite_eq_left rfl, basisMap_mulVec_ket]

/-- A step from a basis state to a basis state, after which the processor neither queries nor stops. -/
theorem run_ket {G : EKEX.GateSet} {k : ℕ} (E : QuantumProcessor G k Bool) (addressing : Addressing) (H : Hash) (deliver) (t asked : ℕ) {s z m}
    (acts : onRegisters E.step.op (ket s) = ket (z, m)) (query : masked E.scratch z E.query = false) (stop : masked E.scratch z E.stop = false) :
    E.run addressing H deliver (t + 1) asked (ket s) = if masked E.scratch z E.session then E.run addressing H deliver t (asked + 1)
        (ket (masked (!E.scratch ·) z, (deliver asked (masked E.scratch z E.alice)).write (masked E.scratch z ∘ E.start) m))
      else E.run addressing H deliver t asked (ket (accessAt E.port (masked (!E.scratch ·) z, m))) := by
  have zero := run_zero E addressing H deliver
  have nothing (U : Op E.Registers) : onRegisters (k := k) U 0 = 0 := by rw [onRegisters_eq, mulVec_zero]
  rw [QuantumProcessor.run, QuantumProcessor.compute, acts, measureThen_ket]
  · simp only [Processor.queries, Processor.timeLeft, query, stop, Bool.false_and, Bool.false_eq_true, ite_false]
    exact if_congr .rfl (measureThen_ket _ _ _ _ fun _ => zero _ _) (measureThen_ket _ _ _ _ fun _ => zero _ _)
  · intro o
    simp only [QuantumProcessor.receive, QuantumProcessor.access, measureThen, mulVec_zero, nothing, ite_self, zero, Finset.sum_const_zero]

/-- A quantum processor with one gate does as the first did. The gate flips wire 3, and sets the scratch qubit 1 every other time. -/
theorem quantum_reads_session (G : EKEX.GateSet) : ∃ E : QuantumProcessor G 260 Bool, ∀ addressing H shown,
    E.strategy addressing 2 1 H shown = if shown 0 false then 1 else 0 := by
  obtain ⟨N, few, ⟨e⟩⟩ := exists_wires le_rfl
  let f : Equiv.Perm (Fin 2 → Bool) := ⟨fun x => ![!x 0, x 1 ^^ !x 0], fun x => ![!x 0, x 1 ^^ x 0], by decide, by decide⟩
  let two : Fin 2 ↪ Fin N := Embedding.trans ⟨(![3, 1] : Fin 2 → Fin 4), by decide⟩ (Embedding.inr.trans (Embedding.inr.trans e))
  obtain ⟨C, length, acts⟩ : ∃ C : QCircuit G.gates (Fin N), C.length = 1 ∧ ∀ z (m : Memory 260), onRegisters C.op (ket (z, m)) =
      ket (fun w => if w = e (.inr (.inr 3)) then !z w else if w = e (.inr (.inr 1)) then z w ^^ !z (e (.inr (.inr 3))) else z w, m) := by
    refine ⟨[⟨_, G.permutation 2 (by decide) f, two⟩], rfl, fun z m => ?_⟩
    simp only [onRegisters_eq, first_ket, QCircuit.op, PlacedGate.op, Matrix.one_mul, onWires_basisMap, basisMap_mulVec_ket]
    refine congrArg (fun y => ket (y, m)) ((eq_overwrite_iff ..).2 ⟨fun w outside => ?_, funext (Fin.forall_fin_two.2 (by simp [two, f]))⟩).symm
    rw [ite_eq_right fun h => outside ⟨0, h.symm⟩, ite_eq_right fun h => outside ⟨1, h.symm⟩]
  refine ⟨⟨demo e few (.inl (.inr (.inr 0))), C, by omega, fun w => decide (w = e (.inr (.inr 1)))⟩, fun addressing H shown => ?_⟩
  rw [QuantumProcessor.strategy, run_ket _ _ _ _ _ _ (acts _ _) (by simp [masked]) (by simp [masked]), ite_eq_left (by simp [masked]),
    run_ket _ _ _ _ _ _ (acts _ _) (by simp [masked]) (by simp [masked]), ite_eq_right (by simp [masked]), QuantumProcessor.run]
  simp [outcomeProb_ket, masked, accessAt_eq, accessVia, work, exchanges,
    show ∀ z v, setData (Embedding.inl.trans e) z v (e (.inl (.inr (.inr 0)))) = v 0 from fun z v => congrFun (dataOf_setData _ z v) 0,
    addCells, dataOf, dataWires, addressOf.eq_unfold, Delivery.write, Delivery.cell, Processor.deliveries, comp_def]

/-- **Nothing is measured unless the processor says so.** Without scratch qubits, a processor with quantum addresses repeats one unitary. -/
theorem repeats_unitary {G : EKEX.GateSet} {k : ℕ} {In : Type} [Bits In] (E : QuantumProcessor G k In) (none : E.scratch = fun _ => false) (H : Hash)
    (deliver) (T : ℕ) (ψ : E.State) : E.run .quantum H deliver T 0 ψ =
      outcomeProb ((basisMap (accessAt E.port) *ᵥ onRegisters E.step.op ·)^[T] ψ) (·.1 E.output) := by
  have zero := run_zero E .quantum H deliver
  have certain {O : Type} [Fintype O] (o : O) (f) (φ : E.State) (next : O → E.State → ℝ) (zero : ∀ o, next o 0 = 0) :
      measureThen (fun _ => o) f φ next = next o (basisMap f *ᵥ φ) :=
    (Finset.sum_eq_single_of_mem o (Finset.mem_univ _) fun _ _ ne => by simp [proj, ne.symm, zero]).trans (by simp [proj])
  induction T generalizing ψ with
  | zero => rw [QuantumProcessor.run]; rfl
  | succ t ih =>
    rw [QuantumProcessor.run, QuantumProcessor.compute, none, iterate_succ_apply, ← ih]
    refine (certain (fun _ => false) id _ _ fun _ => ?_).trans ?_
    · simp only [QuantumProcessor.receive, QuantumProcessor.access, measureThen, mulVec_zero, onRegisters_eq, ite_self, zero, Finset.sum_const_zero]
    · simp only [Processor.queries, Processor.timeLeft, Bool.false_and, Bool.false_eq_true, ite_false, basisMap_id, one_mulVec]
      exact certain (fun _ => false) _ _ _ fun _ => zero _ _

/-- A value that fits into the cells can be written out bit for bit. -/
theorem exists_format {In : Type} [Bits In] {L : ℕ} (fits : len In ≤ 64 * L) :
    ∃ format : In → Delivery L, HasCirc format 0 ∧ ∀ j : Idx In, ∃ i b, ∀ x, (format x i).map (· b) = some (wiresOf x j) := by
  classical
  obtain ⟨u⟩ : Nonempty (Idx In ↪ Fin L × Fin 64) := Embedding.nonempty_of_card_le (by simp [card_idx]; omega)
  refine ⟨fun x i => some fun b => Shared.Quantum.pad u (qubits x) (i, b), ?_, fun j => ⟨(u j).1, (u j).2, fun x => congrArg some (pad_apply u _ j)⟩⟩
  refine IsProj.hasCirc ?_
  rintro ⟨i, _ | ⟨b, ⟨⟩⟩⟩
  · exact .inr ⟨1, rfl⟩
  by_cases used : (i, b) ∈ Set.range u
  · obtain ⟨j, e⟩ := used
    exact .inl ⟨j, funext fun x => (F2.ofBool_toBool _).symm.trans (congrArg F2.ofBool (e ▸ pad_apply u (qubits x) j).symm)⟩
  · exact .inr ⟨0, funext fun x => congrArg F2.ofBool (pad_of_notMem u (qubits x) used).symm⟩

theorem session_fits {P : Protocol} {I : Implementation P} (admissible : I.Admissible) : len (I.Transcript × Option Key) ≤ 64 * (2 ^ 57 + 2 ^ 10) := by
  have := admissible.short
  circuit

/-- **A processor can be shown every bit of a session,** within the limits on its format. -/
theorem shows_session {P : Protocol} {I : Implementation P} (admissible : I.Admissible) :
    ∃ format : I.Transcript × Option Key → Delivery (2 ^ 57 + 2 ^ 10), HasCirc format (2 ^ 80) ∧
      ∀ j, ∃ i b, ∀ x, (format x i).map (· b) = some (wiresOf x j) :=
  (exists_format (session_fits admissible)).imp fun _ h => ⟨h.1.mono (Nat.zero_le _), h.2⟩

end EKEX.Unrolling
