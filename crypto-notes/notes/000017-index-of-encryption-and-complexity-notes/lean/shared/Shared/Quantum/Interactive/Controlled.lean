import Shared.Quantum.Interactive.Runs
import Shared.Quantum.Interactive.Tests
import Shared.Quantum.Circuits.Attackers

/-! # Tests that also read classical data

Such a test may compute on its data, write the result to the quantum state, and measure the state to get more data. So it can run a
circuit whose classical oracle is itself a Boolean circuit. When the quantum state is fixed advice, the test is an attacker in the
sense of `HasQCirc`. -/

noncomputable section
namespace Shared.Quantum.Interactive
open Matrix Complexity Cryptography

variable {G : Set QGate} {X Y : Type} [Bits X] [Bits Y] {n s t : ℕ}

/-- Positions of bits are compared classically. -/
local instance decidableEqIdx : DecidableEq (Idx X) := Classical.decEq _

/-- Strings over `F2` as strings over `Bool`. -/
def boolsEquiv (κ : Type) : (κ → F2) ≃ (κ → Bool) where
  toFun x j := decide (x j = 1)
  invFun v j := if v j then 1 else 0
  left_inv x := funext fun j => (by decide : ∀ c : F2, (if decide (c = 1) then 1 else 0) = c) (x j)
  right_inv v := funext fun j => (by decide : ∀ b : Bool, decide ((if b then 1 else 0 : F2) = 1) = b) (v j)

/-- `F x ψ` is the probability that one circuit of size `s` accepts the bits of `x` and the state `ψ`. -/
def IsControlledTest (G : Set QGate) (F : X → Ket (Fin n → Bool) → ℝ) (s : ℕ) : Prop :=
  ∃ T : Ket (Idx X ⊕ Fin n → Bool) → ℝ, IsTest G T s ∧ ∀ x ψ, F x ψ = T (sideBySide (ket (toBools x)) ψ)

theorem IsTest.controlled {T : Ket (Fin n → Bool) → ℝ} (h : IsTest G T s) : IsControlledTest G (fun _ : X => T) s :=
  ⟨_, h.discard, fun x ψ => (h.sum_ket ψ (toBools x)).symm⟩

namespace IsControlledTest
variable {F : X → Ket (Fin n → Bool) → ℝ}

theorem mono (h : IsControlledTest G F s) (le : s ≤ t) : IsControlledTest G F t :=
  let ⟨T, test, value⟩ := h
  ⟨T, test.mono le, value⟩

/-- Apply a gate, then test. -/
theorem gate (h : IsControlledTest G F s) (g : PlacedGate G (Fin n)) :
    IsControlledTest G (fun x ψ => F x (g.op *ᵥ ψ)) (s + 1) := by
  obtain ⟨T, test, value⟩ := h
  refine ⟨_, test.circuit [g.relabel Function.Embedding.inr], fun x ψ => (value x _).trans (congrArg T ?_)⟩
  rw [QCircuit.op_cons, QCircuit.op_nil, Matrix.one_mul, PlacedGate.op_relabel, onWires_inr_sideBySide]

section Reversible
variable (hG : toffoliHadamard ⊆ G)
include hG

/-- Compute `f x` and add it to the qubits `w`, then test. -/
theorem write (h : IsControlledTest G F s) (w : Idx Y ↪ Fin n) {f : X → Y} (hf : HasCirc f t) :
    IsControlledTest G (fun x ψ => F x (writeBits w (f x) *ᵥ ψ)) (s + 9 * t + n) := by
  obtain ⟨T, test, value⟩ := h
  obtain ⟨f', circuit, agrees⟩ := exists_circuit_on_bools hf
  have placed : HasCirc (fun v => overwrite w (f' v) fun _ => false) t :=
    (IsProj.extend w (IsProj.id (α := Idx Y → Bool)) (.const fun _ => false)).comp_circ circuit
  refine ⟨_, (test.implementable (implementable_xorOracle hG placed)).mono (by rw [Fintype.card_fin]; omega),
    fun x ψ => (value x _).trans (congrArg T (funext fun z => ?_))⟩
  obtain ⟨v, y, rfl⟩ : ∃ v y, Sum.elim v y = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
  rw [xorOracle_mulVec, writeBits_mulVec]
  simp only [sideBySide, Sum.elim_comp_inl, Sum.elim_comp_inr]
  by_cases hv : v = toBools x
  · rw [hv, agrees, placeBits]
  · rw [ket_of_ne hv, zero_mul, zero_mul]

/-- Measure the qubits `w`, compute new data from the old data and the outcome, then test. -/
theorem measure {κ : Type} [Fintype κ] [DecidableEq κ] (h : IsControlledTest G F s) (w : κ → Fin n)
    {f : Y × (κ → F2) → X} (hf : HasCirc f t) :
    IsControlledTest G (fun y ψ => measureBits w ψ fun o => F (f (y, o))) (s + 9 * t + 2 * (Fintype.card κ + len X)) := by
  obtain ⟨T, test, value⟩ := h
  obtain ⟨f', circuit, agrees⟩ := exists_circuit_on_bools hf
  let outcome (z : Idx Y ⊕ Fin n → Bool) (j : κ) : Bool := z (.inr (w j))
  let source : Idx (Y × (κ → F2)) → Idx Y ⊕ Fin n := Sum.map id fun j => w j.1
  have read (y : Y) (z : Fin n → Bool) : outcome (Sum.elim (toBools y) z) = boolsEquiv κ (readBits w z) :=
    ((boolsEquiv κ).apply_symm_apply fun j => z (w j)).symm
  have input (y : Y) (z : Fin n → Bool) : (fun i => Sum.elim (toBools y) z (source i)) = toBools (y, readBits w z) :=
    funext fun | .inl _ => rfl | .inr j => congrFun (read y z) j.1
  have copy : IsProj outcome := .pi fun j => .apply (Sum.inr (w j))
  have select : IsProj fun (z : Idx Y ⊕ Fin n → Bool) i => z (source i) := .pi fun i => .apply (source i)
  have join : IsProj fun p : (κ → Bool) × (Idx X → Bool) => Sum.elim p.1 p.2 := .sumElim IsProj.id.fst IsProj.id.snd
  obtain ⟨T', test', value'⟩ := test.record hG (join.comp_circ ((copy.hasCirc (s := 0)).prodMk (circuit.comp_proj select)))
  refine ⟨T', test'.mono (by rw [card_idx]; omega), fun y ψ => ?_⟩
  dsimp only
  rw [value', measureBits_eq]
  refine Fintype.sum_equiv (boolsEquiv κ) _ _ fun o => (value _ _).trans (congrArg T (funext fun z => ?_))
  simp only [read, input, agrees, Sum.elim_eq_iff, (boolsEquiv κ).injective.eq_iff, sideBySide, collapse_apply, ket_apply]
  by_cases ho : readBits w (z ∘ Sum.inr) = o
  · simp [ho]
  · simp [ho, Ne.symm ho]

/-- Compute new data, then test. -/
theorem comp (h : IsControlledTest G F s) {f : Y → X} (hf : HasCirc f t) :
    IsControlledTest G (fun y => F (f y)) (s + 9 * t + 2 * len X) := by
  obtain ⟨T, test, value⟩ := h.measure hG (Empty.elim : Empty → Fin n) (hf.comp_proj (IsProj.id (α := Y × (Empty → F2))).fst)
  refine ⟨T, test.mono (by simp), fun y ψ => Eq.trans ?_ (value y ψ)⟩
  have same (o : Empty → F2) : collapse Empty.elim o ψ = ψ :=
    funext fun z => (collapse_apply ..).trans (ite_eq_left (funext fun i => i.elim))
  simp [measureBits_eq, same]

/-- Run a circuit whose oracle `O x` is computed from the data, then test. Each step costs at most `cost`. -/
theorem run {q cost : ℕ} (h : IsControlledTest G F s) {O : X → Str q → Y}
    (hO : HasCirc (fun p : X × Str q => O p.1 p.2) t) (cheap : 9 * t + n + 4 * (len X + q) < cost)
    (steps : List (OracleStep G q Y n)) :
    IsControlledTest G (fun x ψ => runSteps (O x) steps ψ (F x)) (s + steps.length * cost) := by
  induction steps with
  | nil => exact h.mono (Nat.le_add_right _ _)
  | cons step steps ih =>
    rw [List.length_cons, Nat.succ_mul]
    cases step with
    | gate g => exact (ih.gate g).mono (by omega)
    | query question answer =>
      have forget := ih.comp hG ((IsProj.id (α := X × Str q)).fst.hasCirc (s := 0))
      have asked := (forget.write hG answer hO).measure hG question (IsProj.id.hasCirc (s := 0))
      refine asked.mono ?_
      simp only [Fintype.card_fin, len_prod, len_fun, len_F2]
      omega

end Reversible

/-- With its quantum state fixed as advice, a test is a quantum attacker. -/
theorem exists_hasQCirc (hG : UnitaryGates G) (h : IsControlledTest G F s) {advice : Advice} {σ : Ket (Fin n → Bool)}
    (allowed : advice.Allows σ) : ∃ D : X → Law F2, HasQCirc G advice D (s + n) ∧ ∀ x, (D x).pr (· = 1) = F x σ := by
  obtain ⟨T, ⟨W, _, _, C, out, size, test⟩, value⟩ := h
  have permitted : advice.Permits (sideBySide σ (zeros : Ket (W → Bool))) :=
    (Advice.allows_iff.1 allowed).sideBySide Advice.permits_zeros
  obtain ⟨outcome, born⟩ : ∃ outcome : (Idx X → Bool) → Law ((Idx X ⊕ Fin n) ⊕ W → Bool),
      ∀ v E, (outcome v).pr E = outcomeProb (C.op *ᵥ sideBySide (sideBySide (ket v) σ) zeros) E :=
    have final (v : Idx X → Bool) := (C.isUnitary_op hG).isState_mulVec
      (((isState_ket v).sideBySide (isState_of_allows allowed)).sideBySide (isState_zeros (ι := W)))
    ⟨fun v => (final v).law, fun v => (final v).pr_law⟩
  let output : Idx F2 ↪ (Idx X ⊕ Fin n) ⊕ W := ⟨fun _ => out, fun _ _ _ => rfl⟩
  have circuit : HasQCircuit G advice (fun v => (outcome v).map (· ∘ output)) (s + n) := by
    refine .of_circuit (Equiv.sumAssoc (Idx X) (Fin n) W).symm C output permitted ?_
      (fun v => sideBySide (sideBySide (ket v) σ) zeros) (fun v z => mul_assoc _ _ _) fun v E => born v fun z => E (z ∘ output)
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨fun x => (outcome (toBools x)).map fun z => if z out then 1 else 0, hasQCirc_iff.2 ⟨_, circuit, fun x => ?_⟩, fun x => ?_⟩
  · have same : ∀ b : Bool, b = decide ((if b then 1 else 0 : F2) = 1) := by decide
    exact Law.map_congr (outcome (toBools x)) (g := fun z => toBools (if z out then 1 else 0 : F2))
      fun z => funext fun _ => same (z out)
  · have same : ∀ b : Bool, (if b then 1 else 0 : F2) = 1 ↔ b = true := by decide
    rw [value, test, ← born]
    exact Law.pr_congr (outcome (toBools x)) fun z => same (z out)

end IsControlledTest

end Shared.Quantum.Interactive
