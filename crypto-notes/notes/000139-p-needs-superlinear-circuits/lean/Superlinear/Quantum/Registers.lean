import Superlinear.Definitions
import Superlinear.Quantum.Gates
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Expectation

/-! # Deferred measurement

A quantum circuit is extended by adding a fresh register and preparing it in a state that depends on the old output
bits. These bits are only read, so it makes no difference that they are measured at the very end. -/

noncomputable section
namespace Superlinear.Quantum
open Complexity Shared.Quantum Matrix Function

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k s t : ℕ}

/-- The mean of `φ` over the outcome of measuring `ψ`. -/
def born {X : Type} [Fintype X] (ψ : Ket X) (φ : X → ℝ) : ℝ := ∑ z, ‖ψ z‖ ^ 2 * φ z

theorem born_ket {X : Type} [Fintype X] [DecidableEq X] (x : X) (φ : X → ℝ) : born (ket x) φ = φ x := by
  rw [born, Fintype.sum_eq_single x fun z hz => by simp [ket_of_ne hz]]
  simp

/-- Measuring the qubits `output` of `ψ` gives the bits of a sample of `μ`. -/
def Measures (ψ : Ket (ι → Bool)) (output : Idx β → ι) (μ : Law β) : Prop :=
  ∀ φ : (Idx β → Bool) → ℝ, (μ.ex fun y => φ (bitsOf y)) = born ψ fun z => φ (z ∘ output)

/-- It is enough to compare the probabilities of events. -/
theorem measures_iff {ψ : Ket (ι → Bool)} {output : Idx β → ι} {μ : Law β} : Measures ψ output μ ↔
    ∀ E : (Idx β → Bool) → Prop, μ.pr (fun y => E (bitsOf y)) = outcomeProb ψ fun z => E (z ∘ output) := by
  classical
  constructor
  · intro h E
    rw [Law.pr_eq, h fun b => if E b then 1 else 0, outcomeProb_eq]
    simp only [born, mul_ite, mul_one, mul_zero]
  · intro h φ
    rw [← Law.ex_map μ bitsOf φ, Law.ex_eq_sum]
    simp only [Law.pr_map, fun b => h (· = b), outcomeProb_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by simp

/-- From the input `x` and some advice, `s` gates prepare the state `ψ x`. The qubits may have any names. -/
def Prepares (k : ℕ) (ψ : α → Ket (ι → Bool)) (s : ℕ) : Prop :=
  ∃ (ρ : Type) (_ : Fintype ρ) (_ : DecidableEq ρ) (name : Idx α ⊕ ρ ≃ ι) (advice : Ket (ρ → Bool)) (U : Op (ι → Bool)),
    IsState advice ∧ HasGates k U s ∧ ∀ x, ψ x = U *ᵥ fun z => inputState (bitsOf x) advice (z ∘ name)

/-- Add a register with its own advice, and apply further gates. -/
theorem Prepares.extend {ψ : α → Ket (ι → Bool)} (h : Prepares k ψ s) {χ : Ket (κ → Bool)} (hχ : IsState χ)
    {W : Op (ι ⊕ κ → Bool)} (hW : HasGates k W t) : Prepares k (fun x => W *ᵥ sideBySide (ψ x) χ) (s + t) := by
  obtain ⟨ρ, _, _, name, advice, U, isState, gates, prepared⟩ := h
  refine ⟨ρ ⊕ κ, inferInstance, inferInstance, (Equiv.sumAssoc _ _ _).symm.trans (name.sumCongr (Equiv.refl κ)),
    sideBySide advice χ, _, isState.sideBySide hχ, hW.mul (gates.embed Embedding.inl), fun x => ?_⟩
  dsimp only
  rw [prepared, ← onWires_inl_sideBySide, mulVec_mulVec]
  exact congrArg _ (funext fun z => mul_assoc _ _ _)

/-- Renaming the qubits does not change a sum over all basis states. -/
theorem sum_rename (e : ι ≃ κ) (F : (ι → Bool) → ℝ) : ∑ z : κ → Bool, F (z ∘ e) = ∑ z, F z :=
  Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl Bool)) F

theorem onWires_rename_mulVec (e : ι ≃ κ) (U : Op (ι → Bool)) (ψ : Ket (ι → Bool)) :
    (onWires e.toEmbedding U *ᵥ fun z => ψ (z ∘ e)) = fun z => (U *ᵥ ψ) (z ∘ e) := by
  funext z
  rw [onWires_mulVec]
  exact congrArg (fun χ => (U *ᵥ χ) (z ∘ e)) (funext fun v => congrArg ψ (overwrite_comp e.toEmbedding v z))

/-- The definition of a quantum circuit, freed from the numbering of its qubits. -/
theorem hasQuantumCirc_iff {f : α → Law β} : HasQuantumCirc k f s ↔
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ψ : α → Ket (ι → Bool)) (output : Idx β → ι),
      Prepares k ψ s ∧ ∀ x, Measures (ψ x) output (f x) := by
  classical
  constructor
  · rintro ⟨a, advice, C, output, isState, size, outcome⟩
    exact ⟨Idx α ⊕ Fin a, inferInstance, inferInstance, fun x => C.op *ᵥ inputState (bitsOf x) advice, output,
      ⟨Fin a, inferInstance, inferInstance, Equiv.refl _, advice, C.op, isState, ⟨C, size, rfl⟩, fun _ => rfl⟩,
      fun x => measures_iff.2 (outcome x)⟩
  · rintro ⟨ι, _, _, ψ, output, ⟨ρ, _, _, name, advice, U, isState, gates, prepared⟩, outcome⟩
    let number := Fintype.equivFin ρ
    let e : ι ≃ Idx α ⊕ Fin (Fintype.card ρ) := name.symm.trans ((Equiv.refl _).sumCongr number)
    obtain ⟨C, size, hC⟩ := gates.embed e.toEmbedding
    refine ⟨_, fun z => advice (z ∘ number), C, e ∘ output, (sum_rename number fun z => ‖advice z‖ ^ 2).trans isState,
      size, fun x => measures_iff.1 fun φ => ?_⟩
    have start : inputState (bitsOf x) (fun z => advice (z ∘ number)) =
        fun z => inputState (bitsOf x) advice ((z ∘ e) ∘ name) := by
      funext z
      have : (z ∘ e) ∘ name = z ∘ (Equiv.refl _).sumCongr number :=
        funext fun i => congrArg (z ∘ (Equiv.refl _).sumCongr number) (name.symm_apply_apply i)
      rw [this]
      rfl
    rw [outcome x φ, hC, start, onWires_rename_mulVec e U fun z => inputState (bitsOf x) advice (z ∘ name), ← prepared]
    exact (sum_rename e _).symm

/-- Wherever the bits of `y` lie, `t` gates prepare beside them a state whose measurement is a sample of `g y`, and they
leave the old qubits as they are. -/
def Appendable (k : ℕ) (g : β → Law γ) (t : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (advice : Ket (κ → Bool)) (state : (Idx β → Bool) → Ket (κ → Bool))
    (output : Idx γ → κ), IsState advice ∧ (∀ y, Measures (state (bitsOf y)) output (g y)) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (place : Idx β → ι), ∃ W : Op (ι ⊕ κ → Bool), HasGates k W t ∧
      ∀ ψ a b, (W *ᵥ sideBySide ψ advice) (Sum.elim a b) = ψ a * state (a ∘ place) b

/-- **The principle of deferred measurement.** -/
theorem Appendable.append {f : α → Law β} {g : β → Law γ} (hg : Appendable k g t) (hf : HasQuantumCirc k f s) :
    HasQuantumCirc k (fun x => (f x).bind fun y => (g y).map fun z => (y, z)) (s + t) := by
  obtain ⟨ι, _, _, ψ, place, prepares, first⟩ := hasQuantumCirc_iff.1 hf
  obtain ⟨κ, _, _, advice, state, output, isState, second, circuit⟩ := hg
  obtain ⟨W, gates, acts⟩ := circuit ι place
  refine hasQuantumCirc_iff.2 ⟨ι ⊕ κ, inferInstance, inferInstance, _, Sum.map place output,
    prepares.extend isState gates, fun x φ => ?_⟩
  have pairBits (y : β) (z : γ) : bitsOf (y, z) = Sum.elim (bitsOf y) (bitsOf z) := by funext i; cases i <;> rfl
  have pairOutput (a : ι → Bool) (b : κ → Bool) :
      Sum.elim (a ∘ place) (b ∘ output) = Sum.elim a b ∘ Sum.map place output := by funext i; cases i <;> rfl
  calc _ = (f x).ex fun y => born (state (bitsOf y)) fun b => φ (Sum.elim (bitsOf y) (b ∘ output)) :=
        (f x).ex_congr fun y => ((g y).ex_congr fun z => congrArg φ (pairBits y z)).trans
          (second y fun c => φ (Sum.elim (bitsOf y) c))
    _ = born (ψ x) fun a => born (state (a ∘ place)) fun b => φ (Sum.elim (a ∘ place) (b ∘ output)) :=
        first x fun c => born (state c) fun b => φ (Sum.elim c (b ∘ output))
    _ = _ := by
        unfold born
        rw [sum_sumElim]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [acts, norm_mul, mul_pow, mul_assoc]
        exact congrArg (fun c => _ * (_ * φ c)) (pairOutput a b)

/-! ## Three things to append -/

/-- A constant is part of the advice. -/
theorem appendable_const (c : γ) : Appendable k (fun _ : β => Law.pure c) 0 := by
  classical
  refine ⟨Idx γ, inferInstance, inferInstance, ket (bitsOf c), fun _ => ket (bitsOf c), id, isState_ket _,
    fun _ φ => (born_ket _ φ).symm, fun ι _ _ _ => ⟨1, .one, fun ψ a b => ?_⟩⟩
  rw [one_mulVec]
  rfl

/-- A Boolean gate writes its value on a fresh qubit. -/
theorem appendable_gate (hk : 3 ≤ k) (op : F2 → F2 → F2) (i j : Idx β) :
    Appendable k (fun y : β => Law.pure (op (bit i y) (bit j y))) 1 := by
  let op' (a b : Bool) : Bool := op (if a then 1 else 0) (if b then 1 else 0) = 1
  refine ⟨Unit, inferInstance, inferInstance, zeros, fun y => ket fun _ => op' (y i) (y j), id, isState_ket _,
    fun y φ => ?_, fun ι _ _ place => ?_⟩
  · have back : ∀ a : F2, (if decide (a = 1) then 1 else 0) = a := by decide
    rw [born_ket]
    exact congrArg φ (funext fun _ => congrArg₂ (fun a b => decide (op a b = 1)) (back _).symm (back _).symm)
  · obtain ⟨W, gates, acts⟩ := exists_toggle (ι := ι ⊕ Unit) hk op'
      (i := .inl (place i)) (j := .inl (place j)) (target := .inr ()) (by simp) (by simp)
    refine ⟨W, gates, fun ψ a b => ?_⟩
    rw [acts, toggle, Sum.update_elim_inr, sideBySide, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp [zeros, ket_apply, funext_iff, Unique.forall_iff]

/-- A quantum circuit runs on a copy of its input. -/
theorem appendable_circuit (hk : 3 ≤ k) {g : β → Law γ} (hg : HasQuantumCirc k g t) : Appendable k g (len β + t) := by
  classical
  obtain ⟨n, advice, C, output, isState, size, outcome⟩ := hg
  refine ⟨Idx β ⊕ Fin n, inferInstance, inferInstance, sideBySide zeros advice, fun y => C.op *ᵥ inputState y advice,
    output, (isState_ket _).sideBySide isState, fun y => measures_iff.2 (outcome y), fun ι _ _ place => ?_⟩
  obtain ⟨W, gates, copies⟩ := exists_copy (ρ := Fin n) hk place Finset.univ
  rw [Finset.card_univ, card_idx] at gates
  refine ⟨_, (HasGates.embed ⟨C, size, rfl⟩ Embedding.inr).mul gates, fun ψ a b => ?_⟩
  have copied : (fun v => (W *ᵥ sideBySide ψ (sideBySide zeros advice)) (overwrite Embedding.inr v (Sum.elim a b))) =
      ψ a • inputState (a ∘ place) advice := by
    funext v
    rw [overwrite_inr, copies]
    refine congrArg (fun c => ψ a * (c * advice (v ∘ .inr))) ?_
    simp [zeros, ket_apply, funext_iff]
  rw [← mulVec_mulVec, onWires_mulVec, copied, mulVec_smul]
  rfl

end Superlinear.Quantum
