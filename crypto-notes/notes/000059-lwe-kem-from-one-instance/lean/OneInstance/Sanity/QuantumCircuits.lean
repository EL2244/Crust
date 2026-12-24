import OneInstance.Cost.Quantum
import Shared.Quantum.Circuits.Measuring

/-!
# Quantum circuits are quantum programs

A program writes its input on qubits with NOT gates, applies the gates of the circuit, and measures the outputs one by one.
-/

noncomputable section
namespace OneInstance
open Complexity Matrix Shared.Quantum Function

variable {G : Set QGate} {price k c : ℕ} {X Y In Out : Type} [Bits Y] {s : State X}

/-- Writing the bits `input x i`, for `i` in a list, on qubits that hold zero. -/
theorem QuantumReaches.load [Finite In] (flip : QGate.not ∈ G) {input : X → In → Bool} (holds : s.Holds input) (w : In ↪ Fin k)
    {p : X → Y → ℝ} (todo : List In) (distinct : todo.Nodup) (start : X → Fin k → Bool)
    (blank : ∀ x, ∀ i ∈ todo, start x (w i) = false) (final : X → Fin k → Bool)
    (written : ∀ x, ∀ i ∈ todo, final x (w i) = input x i) (others : ∀ x q, (∀ i ∈ todo, w i ≠ q) → final x q = start x q)
    (rest : QuantumReaches G price k s (fun x => ket (final x)) c p) :
    QuantumReaches G price k s (fun x => ket (start x)) (price * todo.length + c) p := by
  induction todo generalizing start with
  | nil =>
    obtain rfl : final = start := funext fun x => funext fun q => others x q nofun
    simpa using rest
  | cons i todo next =>
    rw [List.nodup_cons] at distinct
    rw [List.length_cons, Nat.mul_add_one, Nat.add_right_comm, Nat.add_comm]
    refine .gate ⟨.not, flip, wire₁ (w i)⟩ (holds ⟨i, ()⟩) ?_
    have apart (j) (mem : j ∈ todo) : w j ≠ w i := fun same => distinct.1 (w.injective same ▸ mem)
    convert next distinct.2 (fun x => update (start x) (w i) (input x i))
      (fun x j mem => (update_of_ne (apart j mem) _ _).trans (blank x j (.tail _ mem)))
      (fun x j mem => written x j (.tail _ mem)) (fun x q outside => ?_) using 2 with x
    · have zero := blank x i (.head _)
      change (if (if input x i then 1 else 0 : F2) = 1 then onWires (wire₁ (w i)) QGate.not.matrix *ᵥ _ else _) = _
      cases input x i
      · rw [ite_eq_right (by decide), ← zero, update_eq_self]
      · rw [onWires_not, basisMap_mulVec_ket]; simp [zero]
    · by_cases same : q = w i
      · rw [same, update_self]; exact written x i (.head _)
      · rw [update_of_ne same]
        exact others x q (List.forall_mem_cons.2 ⟨Ne.symm same, outside⟩)

/-- Applying the gates of a circuit. -/
theorem QuantumReaches.apply (one : (fun _ => 1) ∈ s.wires) (C : QCircuit G (Fin k)) {ψ : X → Ket (Fin k → Bool)}
    {p : X → Y → ℝ} (rest : QuantumReaches G price k s (fun x => C.op *ᵥ ψ x) c p) :
    QuantumReaches G price k s ψ (price * C.length + c) p := by
  induction C generalizing ψ with
  | nil => simpa [QCircuit.op] using rest
  | cons g C next =>
    rw [List.length_cons, Nat.mul_add_one, Nat.add_right_comm, Nat.add_comm]
    refine .gate g one (next ?_)
    simpa only [ite_true, QCircuit.op, mulVec_mulVec] using rest

/-- Measuring the qubits `out j`, for `j` in a list. The other output bits are those of `known`. -/
theorem QuantumReaches.readOut [Finite Out] [DecidableEq Out] (out : Out → Fin k) (todo : List Out) :
    ∀ {X : Type} {s : State X} (ψ : X → Ket (Fin k → Bool)) (known : X → Out → Bool), s.Holds known →
      QuantumReaches G price k s ψ (price * todo.length) fun x y =>
        outcomeProb (ψ x) fun z => (fun j => if j ∈ todo then z (out j) else known x j) = y := by
  classical
  induction todo with intro X s ψ known holds
  | nil =>
    convert QuantumReaches.stop (c := price * ([] : List Out).length) (ψ := ψ) holds using 1
    funext x y
    by_cases same : known x = y <;> simp [same]
  | cons i todo next =>
    have holds' : s.withOutcome.Holds fun x => update (known x.1) i x.2 := by
      rintro ⟨j, _⟩
      by_cases same : j = i
      · exact .inl (funext fun x => by subst same; exact congrArg (fun b : Bool => if b then (1 : F2) else 0) (update_self ..))
      · refine .inr ⟨_, holds ⟨j, ()⟩, funext fun x => ?_⟩
        exact congrArg (fun b : Bool => if b then (1 : F2) else 0) (update_of_ne same _ _).symm
    rw [List.length_cons, Nat.mul_add_one, Nat.add_comm]
    convert QuantumReaches.measure (ψ := ψ) (out i) (next _ _ holds') using 3 with x y
    simp only [outcomeProb_eq, proj_mulVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have same : (fun j => if j ∈ i :: todo then z (out j) else known x j) =
        fun j => if j ∈ todo then z (out j) else update (known x) i (z (out i)) j := by
      funext j
      by_cases here : j = i <;> simp [here]
    rw [same]
    cases z (out i) <;> simp

/-- A circuit of `s` gates and ancillas costs one more gate for each input bit and one measurement for each output bit. -/
theorem hasQuantumProgram_of_hasQCircuit [Fintype In] [DecidableEq In] [Fintype Out] (flip : QGate.not ∈ G)
    {f : (In → Bool) → Law (Out → Bool)} {size : ℕ} (circuit : HasQCircuit G .classical f size) :
    HasQuantumProgram G price f (price * (Fintype.card In + size + Fintype.card Out)) := by
  classical
  obtain ⟨A, _, small, rfl, computes⟩ := circuit
  let e := Fintype.equivFin (In ⊕ Fin A.ancillas)
  let final (x : In → Bool) (q) : Bool := Sum.elim x (fun _ => false) (e.symm q)
  have runs := QuantumReaches.load (price := price) (s := .start (In → Bool)) (input := id) flip bit_mem_inputs
    (Embedding.inl.trans e.toEmbedding) Finset.univ.toList (Finset.nodup_toList _) (fun _ _ => false) (fun _ _ _ => rfl) final
    (fun x i _ => by simp [final]) (fun x q outside => by
      obtain ⟨i | a, rfl⟩ := e.surjective q
      · exact absurd rfl (outside i (by simp))
      · simp [final])
    (.apply (const_mem_inputs 1) (A.circuit.relabel e.toEmbedding)
      (.readOut (fun j => e (A.output j)) Finset.univ.toList _ (fun _ _ => false) fun _ => const_mem_inputs 0))
  have gates : A.circuit.length ≤ size := (Nat.le_add_right _ _).trans small
  refine ⟨Fintype.card (In ⊕ Fin A.ancillas), ?_⟩
  convert runs.add (price * (size - A.circuit.length)) using 1
  · rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le gates
    simp only [Finset.length_toList, Finset.card_univ, QCircuit.length_relabel, Nat.add_sub_cancel_left]
    ring
  · funext x y
    have start : ket (final x) = fun z => inputState x zeros (z ∘ e) := by
      funext z
      rw [inputState_zeros]
      exact ket_apply_congr ⟨fun same => by rw [same]; funext i; simp [final], fun same => by
        funext q; simp [final, ← same]⟩
    rw [Law.mass, computes, QCircuit.op_relabel, start, onWires_equiv_mulVec, CircuitAlgorithm.probWithAdvice,
      ← outcomeProb_comp_equiv _ _ (renameBits e)]
    simp only [Finset.mem_toList, Finset.mem_univ, ite_true]
    rfl

end OneInstance
