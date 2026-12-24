import DecodingToLWE.Definitions.QuantumAttackers
import Shared.Quantum.Circuits.GateSets

/-! # Running one quantum circuit after another (Section 13.2)

Our quantum circuits measure only at the end. They can be composed all the same, because to copy a qubit with a controlled NOT,
and never to touch the original again, has the same effect as to measure it. They can also run Boolean circuits, because the NOT
and Toffoli gates are products of Hadamard, π/8 and controlled-NOT gates. -/

noncomputable section
namespace DecodingToLWE.Quantum.IsUniversalGateSet
open Complexity Cryptography Matrix Shared.Quantum Function Sum

/-- The smallest set of gates that the paper allows. -/
theorem smallest : IsUniversalGateSet {.hadamard, .phase (Real.pi / 4), .cnot} := by
  refine ⟨Set.toFinite _, ?_, .inl rfl, .inr (.inl rfl), .inr (.inr rfl)⟩
  rintro _ (rfl | rfl | rfl)
  · exact isGateSet_toffoliHadamard.isUnitary _ (.inr (.inr (.inr rfl)))
  · exact QGate.isUnitary_phase _
  · exact isGateSet_toffoliHadamard.isUnitary _ (.inr (.inl rfl))

variable {G : Set QGate} {advice : Advice} {s t : ℕ} (gates : IsUniversalGateSet G)
include gates

section
variable {ι κ In : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype In] [DecidableEq In]

/-- One layer of controlled NOTs adds to each qubit `t` the qubit `source t`, if no qubit is both a source and a target. -/
theorem exists_xors (source : ι → Option ι) (apart : ∀ t i, source t = some i → source i = none) :
    ∃ C : QCircuit G ι, C.length ≤ (Finset.univ.filter fun t => (source t).isSome).card ∧
      ∀ ψ y, (C.op *ᵥ ψ) y = ψ fun t => (source t).elim (y t) fun i => xor (y t) (y i) := by
  suffices part : ∀ S : Finset ι, ∃ C : QCircuit G ι, C.length ≤ S.card ∧
      ∀ ψ y, (C.op *ᵥ ψ) y = ψ fun t => if t ∈ S then (source t).elim (y t) fun i => xor (y t) (y i) else y t by
    obtain ⟨C, short, acts⟩ := part (Finset.univ.filter fun t => (source t).isSome)
    exact ⟨C, short, fun ψ y => (acts ψ y).trans (congrArg ψ (funext fun t => by rcases h : source t with _ | i <;> simp [h]))⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[], le_rfl, by simp⟩
  | insert t S new ih =>
    obtain ⟨C, short, acts⟩ := ih
    rw [Finset.card_insert_of_notMem new]
    rcases h : source t with _ | i
    · refine ⟨C, by omega, fun ψ y => (acts ψ y).trans (congrArg ψ (funext fun j => ?_))⟩
      by_cases e : j = t <;> simp [e, h]
    -- Append the gate from `i` to `t`. No earlier gate reads `t`.
    have unread (j k) (e : source j = some k) : k ≠ t := fun same => by simpa [same, h] using apart j k e
    have ne := unread t i h
    let flip (y : ι → Bool) := update y t (xor (y t) (y i))
    have twice : Involutive flip := fun y => by simp [flip, ne]
    let gate : PlacedGate G ι := ⟨.cnot, gates.cnot, Embedding.embFinTwo ne⟩
    have op : gate.op = basisMap flip := onWires_cnot (Embedding.embFinTwo ne)
    refine ⟨C ++ [gate], by simpa using short, fun ψ y => ?_⟩
    have moved := basisMap_mulVec_image twice.injective (C.op *ᵥ ψ) (flip y)
    rw [twice y, acts] at moved
    rw [QCircuit.op_append, QCircuit.op_cons, QCircuit.op_nil, Matrix.one_mul, ← mulVec_mulVec, op, moved]
    refine congrArg ψ (funext fun j => ?_)
    by_cases e : j = t
    · simp [flip, e, h, new]
    rcases s : source j with _ | k
    · simp [flip, e]
    · simp [flip, e, unread j k s]

/-- In particular, the qubits `pick` of one circuit can be copied to the blank input of another. -/
theorem exists_copy (pick : In → ι) : ∃ C : QCircuit G (ι ⊕ In ⊕ κ), C.length ≤ Fintype.card In ∧
    ∀ ψ σ, C.op *ᵥ sideBySide ψ (sideBySide zeros σ) = fun z => ψ (z ∘ inl) * inputState ((z ∘ inl) ∘ pick) σ (z ∘ inr) := by
  obtain ⟨C, short, acts⟩ := gates.exists_xors (ι := ι ⊕ In ⊕ κ)
    (Sum.elim (fun _ => none) (Sum.elim (fun i => some (inl (pick i))) fun _ => none))
    (by rintro (_ | _ | _) (_ | _) h <;> first | rfl | simp at h)
  refine ⟨C, short.trans ?_, fun ψ σ => funext fun z => (acts _ z).trans ?_⟩
  · refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := Finset.univ) (f := fun i : In => inr (inl i)))
    rintro (_ | _ | _) <;> simp
  · exact congrArg (fun c => ψ _ * (c * σ _)) (ket_apply_congr (by simp [funext_iff]))

/-- **Deferred measurement.** Run one circuit, run a second on its output, and return both outputs. Each has its own advice. -/
theorem then_run {Out : Type} {f : (In → Bool) → Law (ι → Bool)} {g : (ι → Bool) → Law (Out → Bool)}
    (hf : HasQCircuit G advice f s) (hg : HasQCircuit G advice g t) :
    HasQCircuit G advice (fun x => (f x).bind fun m => (g m).map (Sum.elim m)) (s + t + 2 * Fintype.card ι) := by
  obtain ⟨⟨a, A, outA⟩, σ, sizeA : A.length + a ≤ s, allowedA, lawA⟩ := hf
  obtain ⟨⟨b, B, outB⟩, τ, sizeB : B.length + b ≤ t, allowedB, lawB⟩ := hg
  obtain ⟨copy, short, copies⟩ := gates.exists_copy (κ := Fin b) outA
  refine .of_circuit (Equiv.sumAssoc In (Fin a) (ι ⊕ Fin b)).symm (A.relabel Embedding.inl ++ copy ++ B.relabel Embedding.inr)
    (outA.sumMap outB)
    ((Advice.allows_iff.1 allowedA).sideBySide (Advice.permits_zeros.sideBySide (Advice.allows_iff.1 allowedB))) (by simp; omega)
    (fun x => sideBySide (inputState x σ) (sideBySide zeros τ)) (fun x z => mul_assoc _ _ _) fun x E => ?_
  -- The second circuit acts separately on each basis state of the first.
  have second (ψ : Ket (In ⊕ Fin a → Bool)) (χ : (In ⊕ Fin a → Bool) → Ket (ι ⊕ Fin b → Bool)) :
      (onWires Embedding.inr B.op *ᵥ fun z => ψ (z ∘ inl) * χ (z ∘ inl) (z ∘ inr))
        = fun z => ψ (z ∘ inl) * (B.op *ᵥ χ (z ∘ inl)) (z ∘ inr) := funext fun z => by
    rw [onWires_mulVec]
    simp only [overwrite_inr]
    exact congrFun (mulVec_smul B.op (ψ (z ∘ inl)) (χ (z ∘ inl))) (z ∘ inr)
  simp only [QCircuit.op_append, QCircuit.op_relabel, ← mulVec_mulVec]
  rw [onWires_inl_sideBySide, copies, second _ fun y => inputState (y ∘ outA) τ,
    outcomeProb_dependent _ fun y => B.op *ᵥ inputState (y ∘ outA) τ, Law.pr_bind,
    ex_eq_of_pr_eq_outcomeProb (ψ := A.op *ᵥ inputState x σ) (o := (· ∘ outA)) (lawA x)]
  refine Finset.sum_congr rfl fun y _ => congrArg _ (((Law.pr_map ..).trans (lawB _ _)).trans (outcomeProb_congr _ fun v _ => ?_))
  exact iff_of_eq (congrArg E (by ext (_ | _) <;> rfl))

end

variable {X Y Z : Type} [Bits X] [Bits Y] [Bits Z]

/-- The same for values that are encoded as bits. -/
theorem both_outputs {f : X → Law Y} {g : Y → Law Z} (hf : HasQCirc G advice f s) (hg : HasQCirc G advice g t) :
    HasQCirc G advice (fun x => (f x).bind fun y => (g y).map (Prod.mk y)) (s + t + 2 * len Y) := by
  classical
  obtain ⟨F, circuitF, lawF⟩ := hasQCirc_iff.1 hf
  obtain ⟨H, circuitH, lawH⟩ := hasQCirc_iff.1 hg
  have same (x : X) : ((F (toBools x)).bind fun m => (H m).map (Sum.elim m))
      = ((f x).bind fun y => (g y).map (Prod.mk y)).map fun p => Sum.elim (toBools p.1) (toBools p.2) := by
    simp [lawF, lawH]
  exact hasQCirc_iff.2 ⟨_, (gates.then_run circuitF circuitH).mono (by rw [len, Nat.card_eq_fintype_card]),
    fun x => (same x).trans (Law.map_congr _ fun p => by ext (_ | _) <;> rfl)⟩

/-- **Quantum circuits compose,** at the cost of one gate and one ancilla for each bit that is handed on. -/
theorem comp {f : X → Law Y} {g : Y → Law Z} (hf : HasQCirc G advice f s) (hg : HasQCirc G advice g t) :
    HasQCirc G advice (fun x => (f x).bind g) (s + t + 2 * len Y) := (gates.both_outputs hf hg).snd.congr fun x => by simp

/-- The second circuit may also see the input of the first. -/
protected theorem bind {f : X → Law Y} {g : X × Y → Law Z} (hf : HasQCirc G advice f s) (hg : HasQCirc G advice g t) :
    HasQCirc G advice (fun x => (f x).bind fun y => g (x, y)) (s + t + 4 * (len X + len Y)) :=
  ((gates.comp (gates.both_outputs (hasQCirc_id (s := 0)) hf) hg).mono (by rw [len_prod]; omega)).congr fun x => by simp

/-- **A Boolean circuit is a quantum circuit,** of proportional size. -/
theorem of_circ {f : X → Y} (h : HasCirc f s) : HasQCirc G advice (fun x => Law.pure (f x)) (1200 * (s + len Y)) :=
  ((h.hasQCirc isGateSet_standardGates.contains).translate
    (expresses_standardGates gates.hadamard gates.piOverEight gates.cnot) (by omega)).mono (by omega)

end DecodingToLWE.Quantum.IsUniversalGateSet
