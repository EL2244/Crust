import Shared.Quantum.Circuits.Measuring

/-! # Tests of a quantum state

A test is a circuit that receives a quantum state and accepts or rejects. We build tests from the last step backward: each rule
puts one more step in front of a test. The last rule is the principle of deferred measurement. -/

noncomputable section
namespace Shared.Quantum.Interactive
open Matrix Function
open Complexity (HasCirc)

variable {G : Set QGate} {ι κ ρ α β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {s t : ℕ}

/-! ## Renaming and ignoring qubits -/

theorem outcomeProb_onWires_equiv (e : κ ≃ ι) (U : Op (κ → Bool)) (ψ : Ket (ι → Bool)) (out : κ) :
    outcomeProb (onWires e.toEmbedding U *ᵥ ψ) (fun z => z (e out) = true) =
      outcomeProb (U *ᵥ fun y => ψ (y ∘ e.symm)) fun y => y out = true := by
  have same : ψ = fun z => ψ ((z ∘ e) ∘ e.symm) := funext fun z => congrArg ψ ((renameBits e).symm_apply_apply z).symm
  rw [(congrArg (onWires e.toEmbedding U *ᵥ ·) same).trans (onWires_equiv_mulVec e U fun y => ψ (y ∘ e.symm))]
  exact outcomeProb_comp_equiv (U *ᵥ fun y => ψ (y ∘ e.symm)) (fun y => y out = true) (renameBits e)

theorem outcomeProb_onWires_inr (U : Op (κ → Bool)) (ψ : Ket (ρ ⊕ κ → Bool)) (out : κ) :
    outcomeProb (onWires Embedding.inr U *ᵥ ψ) (fun z => z (.inr out) = true) =
      ∑ r, outcomeProb (U *ᵥ fun y => ψ (Sum.elim r y)) fun y => y out = true := by
  simp only [outcomeProb_eq]
  rw [sum_sumElim]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
  rw [onWires_mulVec, funext fun v => congrArg ψ (overwrite_inr v (Sum.elim r y))]
  rfl

theorem xorOracle_mulVec (f : (ι → Bool) → κ → Bool) (ψ : Ket (ι ⊕ κ → Bool)) (x : ι → Bool) (y : κ → Bool) :
    (xorOracle f *ᵥ ψ) (Sum.elim x y) = ψ (Sum.elim x fun k => xor (y k) (f x k)) := by
  rw [xorOracle, basisMap_mulVec_of_involutive fun z => by ext (_ | _) <;> simp]
  rfl

/-! ## Tests -/

/-- `T ψ` is the probability that one circuit, with at most `s` gates and ancillas, accepts the state `ψ`. -/
def IsTest (G : Set QGate) (T : Ket (ι → Bool) → ℝ) (s : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : QCircuit G (ι ⊕ W)) (out : ι ⊕ W),
    C.length + Fintype.card W ≤ s ∧ ∀ ψ, T ψ = outcomeProb (C.op *ᵥ sideBySide ψ zeros) fun z => z out = true

namespace IsTest
variable {T : Ket (ι → Bool) → ℝ}

theorem mono (h : IsTest G T s) (le : s ≤ t) : IsTest G T t :=
  let ⟨W, _, _, C, out, size, h⟩ := h
  ⟨W, _, _, C, out, size.trans le, h⟩

protected theorem congr {T' : Ket (ι → Bool) → ℝ} (h : IsTest G T s) (same : ∀ ψ, T ψ = T' ψ) : IsTest G T' s :=
  funext same ▸ h

protected theorem map_zero (h : IsTest G T s) : T (fun _ => 0) = 0 := by
  obtain ⟨W, _, _, C, out, -, h⟩ := h
  have zero : sideBySide (fun _ : ι → Bool => 0) (zeros : Ket (W → Bool)) = 0 := funext fun _ => zero_mul _
  simp [h, zero, outcomeProb_eq]

/-- A test does not notice further qubits in a basis state. -/
theorem sum_ket (h : IsTest G T s) (ψ : Ket (ι → Bool)) (x : ρ → Bool) : ∑ r, T (fun y => ket x r * ψ y) = T ψ := by
  rw [Fintype.sum_eq_single x fun r hr => by simpa only [ket_of_ne hr, zero_mul] using h.map_zero]
  simp only [ket_self, one_mul]

theorem of_equiv {W : Type} [Fintype W] [DecidableEq W] (e : κ ≃ ι ⊕ W) (C : QCircuit G κ) (out : κ)
    (size : C.length + Fintype.card W ≤ s)
    (h : ∀ ψ, T ψ = outcomeProb (C.op *ᵥ fun y => sideBySide ψ zeros (y ∘ e.symm)) fun z => z out = true) : IsTest G T s :=
  ⟨W, inferInstance, inferInstance, C.relabel e.toEmbedding, e out, by simpa using size, fun ψ => by
    rw [QCircuit.op_relabel, outcomeProb_onWires_equiv, h]⟩

/-- Measure one qubit. -/
theorem qubit (out : ι) : IsTest G (fun ψ => outcomeProb ψ fun z => z out = true) 0 :=
  ⟨Fin 0, inferInstance, inferInstance, [], .inl out, by simp, fun ψ => by
    rw [QCircuit.op_nil, one_mulVec]
    exact (outcomeProb_sideBySide_left ψ isState_zeros fun z => z out = true).symm⟩

/-- Rename the qubits, then test. -/
theorem rename (h : IsTest G T s) (e : ι ≃ κ) : IsTest G (fun ψ : Ket (κ → Bool) => T fun y => ψ (y ∘ e.symm)) s :=
  let ⟨W, _, _, C, out, size, h⟩ := h
  of_equiv (e.sumCongr (Equiv.refl W)) C out size fun _ => h _

/-- Add fresh qubits, then test. -/
theorem ancillas {T : Ket (ι ⊕ κ → Bool) → ℝ} (h : IsTest G T s) :
    IsTest G (fun ψ => T (sideBySide ψ zeros)) (s + Fintype.card κ) := by
  obtain ⟨W, _, _, C, out, size, h⟩ := h
  refine of_equiv (Equiv.sumAssoc ι κ W) C out (by rw [Fintype.card_sum]; omega) fun ψ => ?_
  rw [h, ← sideBySide_zeros (ι := κ) (κ := W)]
  exact congrArg (fun φ => outcomeProb (C.op *ᵥ φ) _) (funext fun y => mul_assoc _ _ _)

/-- Set some qubits aside for good, then test. -/
theorem discard (h : IsTest G T s) : IsTest G (fun ψ : Ket (ρ ⊕ ι → Bool) => ∑ r, T fun y => ψ (Sum.elim r y)) s := by
  obtain ⟨W, _, _, C, out, size, h⟩ := h
  refine of_equiv (Equiv.sumAssoc ρ ι W).symm (C.relabel Embedding.inr) (.inr out) (by simpa using size) fun ψ => ?_
  rw [QCircuit.op_relabel, outcomeProb_onWires_inr]
  refine Finset.sum_congr rfl fun r _ => (h _).trans (congrArg (fun φ => outcomeProb (C.op *ᵥ φ) _) (funext fun y => ?_))
  exact congrArg (ψ · * zeros (y ∘ Sum.inr)) (by ext (_ | _) <;> rfl)

/-- Run a circuit, then test. -/
theorem circuit (h : IsTest G T s) (D : QCircuit G ι) : IsTest G (fun ψ => T (D.op *ᵥ ψ)) (s + D.length) := by
  obtain ⟨W, _, _, C, out, size, h⟩ := h
  refine ⟨W, inferInstance, inferInstance, D.relabel Embedding.inl ++ C, out, ?_, fun ψ => (h _).trans ?_⟩
  · rw [List.length_append, QCircuit.length_relabel]
    omega
  · rw [QCircuit.op_append, QCircuit.op_relabel, ← mulVec_mulVec, onWires_inl_sideBySide]

/-- Run a circuit with clean ancillas, then test. -/
theorem implementable (h : IsTest G T s) {U : Op (ι → Bool)} {a d : ℕ} (hU : Implementable G U t a d) :
    IsTest G (fun ψ => T (U *ᵥ ψ)) (s + t + a) := by
  obtain ⟨C, size, -, implements⟩ := hU
  refine ((((h.discard (ρ := Fin a)).rename (Equiv.sumComm _ _)).circuit C).ancillas.mono ?_).congr fun ψ => ?_
  · rw [Fintype.card_fin]
    omega
  · rw [implements.mulVec_eq, ← h.sum_ket (U *ᵥ ψ) fun _ : Fin a => false]
    exact Finset.sum_congr rfl fun r _ => congrArg T (funext fun y => mul_comm _ _)

/-- **Deferred measurement.** From a classical string `x` and the basis state of `ψ`, a Boolean circuit `f` computes a record and
a new classical string. The record is set aside, which has the effect of measuring it. Then we test the rest. -/
theorem record (hG : toffoliHadamard ⊆ G) {T : Ket (β ⊕ ι → Bool) → ℝ} (h : IsTest G T s)
    {f : (α ⊕ ι → Bool) → κ ⊕ β → Bool} (hf : HasCirc f t) :
    ∃ T' : Ket (α ⊕ ι → Bool) → ℝ, IsTest G T' (s + 9 * t + 2 * (Fintype.card κ + Fintype.card β)) ∧
      ∀ x ψ, T' (sideBySide (ket x) ψ) =
        ∑ o, T fun y => if Sum.elim o (y ∘ Sum.inl) = f (Sum.elim x (y ∘ Sum.inr)) then ψ (y ∘ Sum.inr) else 0 := by
  let e : (α ⊕ κ) ⊕ β ⊕ ι ≃ (α ⊕ ι) ⊕ κ ⊕ β :=
    ((Equiv.refl _).sumCongr (Equiv.sumComm β ι)).trans (Equiv.sumSumSumComm α κ ι β)
  refine ⟨_, (((h.discard (ρ := α ⊕ κ)).rename e).implementable (implementable_xorOracle hG hf)).ancillas.mono
    (by rw [Fintype.card_sum]; omega), fun x ψ => ?_⟩
  have regroup (a : α → Bool) (o : κ → Bool) (y : β ⊕ ι → Bool) :
      Sum.elim (Sum.elim a o) y ∘ e.symm = Sum.elim (Sum.elim a (y ∘ Sum.inr)) (Sum.elim o (y ∘ Sum.inl)) := by
    ext ((_ | _) | (_ | _)) <;> rfl
  have blank (u v : κ ⊕ β → Bool) : zeros (fun k => xor (u k) (v k)) = if u = v then 1 else 0 :=
    have cancel : ∀ a b : Bool, xor a b = false ↔ a = b := by decide
    (ket_apply _ _).trans (if_congr (funext_iff.trans ((forall_congr' fun _ => cancel _ _).trans funext_iff.symm)) rfl rfl)
  rw [sum_sumElim]
  simp only [regroup, xorOracle_mulVec]
  simp only [sideBySide, Sum.elim_comp_inl, Sum.elim_comp_inr, blank]
  rw [Fintype.sum_eq_single x fun a ha => by simp only [ket_of_ne ha, zero_mul, h.map_zero, Finset.sum_const_zero]]
  simp only [ket_self, one_mul, mul_ite, mul_one, mul_zero]

end IsTest

end Shared.Quantum.Interactive
