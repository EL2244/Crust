import EKEX.Processor.Examples
import EKEX.Sessions.Quantum.Programs
import Shared.Quantum.Circuits.Reversible

/-! # A quantum processor can run a classical one

The new registers are computed into scratch qubits, together with a copy of the old ones. The copy erases the registers, which then take
their new values. All scratch qubits are measured, and the outcome tells the processor what the classical one would do. -/

noncomputable section
namespace EKEX
open Complexity Function Matrix Shared.Quantum Unrolling
variable {k : ℕ} {In : Type} [Bits In]

/-- The processor tosses no coins, is a little smaller than allowed, and clears the wires for the answer to a query in every step. -/
def ClassicalProcessor.Plain (E : ClassicalProcessor k In) : Prop :=
  E.wires ≤ 2 ^ 36 ∧ (∀ i j, E.port (.inr (.inr i)) ≠ E.hash (.inr j)) ∧
    ∃ f, HasCirc f (2 ^ 36) ∧ (∀ x, E.step x = f x.1) ∧ ∀ z j, f z (E.hash (.inr j)) = false

/-- A circuit that writes `f z` over the registers `z`, and into scratch qubits. -/
theorem exists_overwriting (G : EKEX.GateSet) {W s : ℕ} {f : (Fin W → Bool) → Fin W → Bool} (h : HasCirc f s) :
    ∃ (kept seen : Fin W ↪ Fin (3 * W + s)) (C : QCircuit G.gates (Fin (3 * W + s))), C.length ≤ 8 * s + 4 * W ∧ (∀ v w, kept v ≠ seen w) ∧
      ∀ z, ∃ y, C.op *ᵥ ket (overwrite kept z fun _ => false) = ket y ∧ y ∘ kept = f z ∧ y ∘ seen = f z := by
  have both : HasCirc (fun z : Fin W → Bool => (Sum.elim (f z) z : Fin W ⊕ Fin W → Bool)) s := by
    obtain ⟨n, le, S, gates, outputs⟩ := h
    refine ⟨n, le, S, gates, ?_⟩
    rintro ⟨w | w, ⟨⟩⟩
    exacts [outputs ⟨w, ()⟩, gates.subset (IsProj.apply (δ := fun _ : Fin W => Bool) w ())]
  obtain ⟨C, size, -, implements⟩ := implementable_xorOracle_reversible both
  let state (a b c : Fin W → Bool) : (Fin W ⊕ Fin W ⊕ Fin W) ⊕ Fin s → Bool := Sum.elim (Sum.elim a (Sum.elim b c)) fun _ => false
  let R : Fin W ↪ (Fin W ⊕ Fin W ⊕ Fin W) ⊕ Fin s := Embedding.inl.trans Embedding.inl
  have first : ReversiblyTakes (fun z => state z (fun _ => false) fun _ => false) (fun z => state z (f z) z) (8 * s + 2 * W) := by
    refine ⟨C, by simpa [two_mul] using size, fun z => ?_⟩
    have := implements.mulVec_eq (ket (Sum.elim z (Sum.elim (fun _ => false) fun _ => false)))
    rw [xorOracle, basisMap_mulVec_ket, zeros, sideBySide_ket, sideBySide_ket] at this
    refine this.trans (congrArg ket ?_)
    ext ((_ | _ | _) | _) <;> simp [state]
  have add (a b c v : (Fin W → Bool) → Fin W → Bool) (source : Fin W → Fin W ⊕ Fin W) (reads : ∀ z w, v z w = Sum.elim (b z) (c z) (source w)) :
      ReversiblyTakes (fun z => state (a z) (b z) (c z)) (fun z => state (fun w => xor (a z w) (v z w)) (b z) (c z)) W := by
    have := ReversiblyTakes.copy (f := fun z => state (a z) (b z) (c z)) R v fun w =>
      Or.inr ⟨.inl (.inr (source w)), by rintro ⟨_, ⟨⟩⟩, fun z => reads z w⟩
    rw [Fintype.card_fin] at this
    refine this.congr (fun _ => rfl) fun z => ((eq_overwrite_iff R _ (state (fun w => xor (a z w) (v z w)) (b z) (c z)) _).2 ⟨?_, rfl⟩).symm
    rintro ((w | _) | _) outside
    exacts [(outside ⟨w, rfl⟩).elim, rfl, rfl]
  obtain ⟨D, short, acts⟩ := (first.trans (add (fun z => z) f (fun z => z) (fun z => z) .inr fun _ _ => rfl)).trans
    (add (fun z w => xor (z w) (z w)) f (fun z => z) f .inl fun _ _ => rfl)
  have gates : reversibleGates ⊆ G.gates := reversibleGates_subset.trans (Watching.universal G)
  have e : (Fin W ⊕ Fin W ⊕ Fin W) ⊕ Fin s ≃ Fin (3 * W + s) := Fintype.equivFinOfCardEq (by simp; omega)
  refine ⟨R.trans e.toEmbedding, (Embedding.inl.trans (Embedding.inr.trans Embedding.inl)).trans e.toEmbedding,
    (D.ofSubset gates).relabel e.toEmbedding, by simp; omega, by simp [R], fun z =>
      ⟨state (fun w => xor (xor (z w) (z w)) (f z w)) (f z) z ∘ e.symm, ?_, by ext; simp [R, state], by ext; simp [state]⟩⟩
  have start : overwrite (R.trans e.toEmbedding) z (fun _ => false) ∘ e = state z (fun _ => false) fun _ => false := by
    ext ((w | w) | w)
    · exact overwrite_apply (R.trans e.toEmbedding) z _ w
    · rw [Function.comp_apply, overwrite_of_notMem _ _ _ (by simp [R])]; cases w <;> rfl
    · exact overwrite_of_notMem _ _ _ (by simp [R])
  rw [QCircuit.op_relabel, QCircuit.op_ofSubset, mulVec_ket]
  funext y
  rw [onWires_equiv_apply, start]
  refine (congrFun ((mulVec_ket _ _).symm.trans (acts z)) _).trans ?_
  rw [ket_apply, ket_apply]
  exact if_congr (Equiv.eq_comp_symm e y _).symm rfl rfl

/-- **A quantum processor does whatever a plain classical one does,** with the same table, format and number of steps. -/
theorem ClassicalProcessor.Plain.exists_quantum (G : EKEX.GateSet) {E : ClassicalProcessor k In} (plain : E.Plain) :
    ∃ Q : QuantumProcessor G k In, Q.table = E.table ∧ (⟨Q.cells, Q.format⟩ : Σ c, In → Delivery c) = ⟨E.cells, E.format⟩ ∧
      ∀ addressing T n H shown, Q.strategy addressing T n H shown = E.strategy T n H shown := by
  classical
  obtain ⟨few, apart, f, circuit, coinless, clears⟩ := plain
  obtain ⟨kept, seen, C, size, disjoint, acts⟩ := exists_overwriting G circuit
  let Q : QuantumProcessor G k In :=
    { E.toProcessor with
      wires := 3 * E.wires + 2 ^ 36, few := by omega, port := E.port.trans kept, hash := E.hash.trans kept, session := seen E.session
      alice := seen E.alice, start := seen ∘ E.start, query := seen E.query, stop := seen E.stop, output := kept E.output
      step := C, small := by omega, scratch := fun w => w ∉ Set.range kept }
  let lay (z : E.Registers) : Q.Registers := overwrite kept z fun _ => false
  have laid (z w) : lay z (kept w) = z w := overwrite_apply ..
  have write {κ : Type} (u : κ ↪ Fin E.wires) (v z) : overwrite (u.trans kept) v (lay z) = lay (overwrite u v z) := by
    refine (eq_overwrite_iff ..).2 ⟨fun w outside => ?_, funext fun w => ?_⟩
    · exact (overwrite_of_notMem _ _ _ fun ⟨i, hi⟩ => outside ⟨u i, hi⟩).trans (overwrite_of_notMem _ _ _ outside)
    by_cases inside : w ∈ Set.range u
    · obtain ⟨i, rfl⟩ := inside
      exact (overwrite_apply (u.trans kept) v _ i).trans (overwrite_apply ..).symm
    · exact (overwrite_of_notMem _ _ _ fun ⟨i, hi⟩ => inside ⟨i, kept.injective hi⟩).trans ((laid ..).trans (overwrite_of_notMem _ _ _ inside).symm)
  have access (z m) : accessAt Q.port (lay z, m) = (lay (accessAt E.port (z, m)).1, (accessAt E.port (z, m)).2) := by
    have port : lay z ∘ Q.port = z ∘ E.port := funext fun _ => laid ..
    simp only [accessAt, port]
    exact Prod.ext (write ((Embedding.inr.trans Embedding.inr).trans E.port) _ z) rfl
  have query (H : Hash) (z m) (blank : ∀ j, z (E.hash (.inr j)) = false) : onRegisters (k := k) (onWires Q.hash (xorOracle H)) (ket (lay z, m)) =
      ket (lay (extend (E.hash ∘ .inr) (H (z ∘ E.hash ∘ .inl)) z), m) := by
    have wires : lay z ∘ Q.hash = z ∘ E.hash := funext fun _ => laid ..
    rw [onRegisters_eq, first_ket, xorOracle, onWires_basisMap, basisMap_mulVec_ket, basisMap_mulVec_ket, wires]
    refine congrArg (fun y => ket (y, m)) ((write E.hash _ z).trans (congrArg lay (Eq.symm ((eq_overwrite_iff ..).2 ⟨fun w outside => ?_, ?_⟩))))
    · exact extend_apply' _ _ _ fun ⟨j, hj⟩ => outside ⟨_, hj⟩
    ext (i | j)
    · exact extend_apply' _ _ _ fun ⟨j, hj⟩ => Sum.inr_ne_inl (E.hash.injective hj)
    · simp only [Function.comp_apply, Sum.elim_inr, blank, Bool.false_xor]
      exact (E.hash.injective.comp Sum.inr_injective).extend_apply _ _ j
  refine ⟨Q, rfl, rfl, fun addressing T n H shown => ?_⟩
  suffices all : ∀ asked z m, Q.run addressing H (E.deliveries shown) T asked (ket (lay z, m)) = E.run H (E.deliveries shown) T asked (z, m) by
    have empty : lay (fun _ => false) = fun _ => false := overwrite_self kept fun _ => false
    exact (congrArg (fun y => Q.run addressing H _ T 0 (ket (y, E.table))) empty).symm.trans (all ..)
  generalize E.deliveries shown = deliver
  have zero := run_zero Q addressing H deliver
  have nothing (U : Op Q.Registers) : onRegisters (k := k) U 0 = 0 := by rw [onRegisters_eq, mulVec_zero]
  induction T using Nat.strong_induction_on with | _ T ih => ?_
  intro asked z m
  rcases T with _ | t <;> rw [QuantumProcessor.run, ClassicalProcessor.run]
  · rw [outcomeProb_ket]; exact if_congr (iff_of_eq (congrArg (· = true) (laid z E.output))) rfl rfl
  obtain ⟨y, step, new, told⟩ := acts z
  have stepped : onRegisters Q.step.op (ket (lay z, m)) = ket (y, m) := by rw [onRegisters_eq, first_ket, step, basisMap_mulVec_ket]
  have outcome (w) : masked Q.scratch y (seen w) = f z w := by
    simp only [masked, Q, decide_eq_true (show seen w ∉ Set.range kept from fun ⟨v, hv⟩ => disjoint v w hv), Bool.true_and]
    exact congrFun told w
  have left : masked (!Q.scratch ·) y = lay (f z) := by
    refine (eq_overwrite_iff ..).2 ⟨fun w outside => by simp only [masked, Q, decide_eq_true outside]; rfl, funext fun w => ?_⟩
    simpa [masked, Q] using congrFun new w
  have finish (asked) (a : E.Registers × Memory k) (blank : ∀ j, a.1 (E.hash (.inr j)) = false) :
      Q.run addressing H deliver (Q.timeLeft t (masked Q.scratch y)) asked (if Q.queries t (masked Q.scratch y) then
        onRegisters (onWires Q.hash (xorOracle H)) (ket (lay a.1, a.2)) else ket (lay a.1, a.2)) =
      E.run H deliver (E.timeLeft t (f z)) asked
        (if E.queries t (f z) then extend (E.hash ∘ .inr) (H (a.1 ∘ E.hash ∘ .inl)) a.1 else a.1, a.2) := by
    have time : Q.timeLeft t (masked Q.scratch y) = E.timeLeft t (f z) := by
      simp only [Processor.timeLeft, show Q.stop = seen E.stop from rfl, show Q.query = seen E.query from rfl, outcome]
    have asks : Q.queries t (masked Q.scratch y) = E.queries t (f z) := by
      simp only [Processor.queries, show Q.query = seen E.query from rfl, outcome]
    rw [time, asks, query H _ _ blank, ← ih _ (Nat.lt_succ_of_le Processor.timeLeft_le)]
    split_ifs <;> rfl
  rw [QuantumProcessor.compute, stepped, measureThen_ket]
  swap
  · intro o
    simp only [QuantumProcessor.receive, QuantumProcessor.access, measureThen, mulVec_zero, nothing, ite_self, zero, Finset.sum_const_zero]
  have start : masked Q.scratch y ∘ Q.start = f z ∘ E.start := funext fun _ => outcome _
  simp only [coinless, Law.ex_const, Prod.map_apply, id, left, start, show Q.session = seen E.session from rfl,
    show Q.alice = seen E.alice from rfl, outcome]
  cases session : f z E.session <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [QuantumProcessor.access, measureThen_ket _ _ _ _ fun _ => by simp only [nothing, ite_self, zero], access]
    exact finish asked _ fun j => (extend_apply' _ _ _ fun ⟨i, hi⟩ => apart i j hi).trans (clears z j)
  · rw [QuantumProcessor.receive, measureThen_ket _ _ _ _ fun _ => by simp only [nothing, ite_self, zero]]
    exact finish (asked + 1) (f z, _) (clears z)

end EKEX
