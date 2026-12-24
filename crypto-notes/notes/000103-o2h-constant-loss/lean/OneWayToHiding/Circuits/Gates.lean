import OneWayToHiding.Circuits.Programs

/-! # The extractors' own gates

Nearly all of them apply to one qubit a unitary that is chosen by at most two other qubits. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q κ : Type} [Fintype Q] [DecidableEq Q]

/-- `M` is a unitary on at most three of the qubits. -/
def IsGate (M : Op (Q → Bool)) : Prop := ∃ g : PlacedGate (gatesOn 3) Q, g.op = M

open Classical in
/-- The gate with the operator `M`. If there is none, it is the identity, so that a program can be written down first and
checked afterwards. -/
def gateOf (M : Op (Q → Bool)) : PlacedGate (gatesOn 3) Q :=
  if h : IsGate M then h.choose else ⟨⟨0, 1⟩, ⟨Nat.zero_le 3, isUnitary_one⟩, .ofIsEmpty⟩

omit [Fintype Q] [DecidableEq Q] in
theorem IsGate.op_gateOf {M : Op (Q → Bool)} (h : IsGate M) : (gateOf M).op = M := by
  rw [gateOf, dite_eq_left h]; exact h.choose_spec

/-- The instruction that applies the gate `M`. -/
abbrev Instruction.gate (M : Op (Q → Bool)) : Instruction a b Q := .apply (.gate (gateOf M))

theorem IsGate.op_gate {M : Op (Q → Bool)} (h : IsGate M) (O side : Oracle a b) (S : Set (Bits a)) :
    (Instruction.gate M).op O side S = M := h.op_gateOf

omit [Fintype Q] [DecidableEq Q] in
theorem isGate_onWires [Fintype κ] [DecidableEq κ] (card : Fintype.card κ ≤ 3) (w : κ ↪ Q) {U : Op (κ → Bool)}
    (hU : IsUnitary U) : IsGate (onWires w U) := by
  let e := Fintype.equivFin κ
  refine ⟨⟨⟨_, onWires e.toEmbedding U⟩, ⟨card, IsIsometry.onWires hU _⟩, e.symm.toEmbedding.trans w⟩, ?_⟩
  refine (onWires_onWires ..).trans (congrArg (onWires · U) ?_)
  ext k; exact congrArg w (e.symm_apply_apply k)

/-! ## An operator on one qubit, chosen by the others -/

/-- Applies `U z` to the qubit `t` in the basis state `z`. It is meant for `U` that does not read `t`. -/
def onQubit (t : Q) (U : (Q → Bool) → Op Bool) : Op (Q → Bool) :=
  of fun y x => ∑ v, if x = update y t v then U y (y t) v else 0

theorem onQubit_mulVec (t : Q) (U : (Q → Bool) → Op Bool) (ψ : Ket (Q → Bool)) (z : Q → Bool) :
    (onQubit t U *ᵥ ψ) z = ∑ v, U z (z t) v * ψ (update z t v) := by
  simp only [mulVec, dotProduct, onQubit, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => by simp

/-- Flip the qubit `t` if `f` holds. -/
def flipIf (t : Q) (f : (Q → Bool) → Bool) (z : Q → Bool) : Q → Bool := update z t (xor (z t) (f z))

omit [Fintype Q] in
theorem flipIf_involutive {t : Q} {f : (Q → Bool) → Bool} (h : ∀ z v, f (update z t v) = f z) : Involutive (flipIf t f) :=
  fun z => by simp [flipIf, h]

theorem isUnitary_onQubit {t : Q} {U : (Q → Bool) → Op Bool} (reads : ∀ z v, U (update z t v) = U z)
    (hU : ∀ z, IsUnitary (U z)) : IsUnitary (onQubit t U) := by
  have pairs (φ : Ket (Q → Bool)) : ∑ z, normSq (fun v => φ (update z t v)) = 2 * normSq φ := by
    have flip := flipIf_involutive (t := t) (f := fun _ => true) fun _ _ => rfl
    rw [two_mul]
    have moved : normSq (fun z => φ (flipIf t (fun _ => true) z)) = normSq φ := normSq_comp_equiv φ flip.toPerm
    conv_rhs => rhs; rw [← moved]
    simp only [normSq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have same := update_eq_self t z
    cases h : z t <;> rw [h] at same <;> simp [flipIf, h, same, add_comm]
  refine isIsometry_of_normSq fun ψ => mul_left_cancel₀ two_ne_zero ?_
  rw [← pairs, ← pairs]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← IsIsometry.normSq_mulVec (hU z) fun v => ψ (update z t v)]
  simp only [onQubit_mulVec, reads, update_self, update_idem]; rfl

/-- A unitary on one qubit, chosen by at most two others, is a gate. -/
theorem isGate_onQubit {t : Q} {U : (Q → Bool) → Op Bool} (controls : List Q) (few : controls.length ≤ 2)
    (ht : t ∉ controls) (reads : ∀ z z', (∀ q ∈ controls, z q = z' q) → U z = U z') (hU : ∀ z, IsUnitary (U z)) :
    IsGate (onQubit t U) := by
  let s := (t :: controls).toFinset
  let w : {q // q ∈ s} ↪ Q := ⟨Subtype.val, Subtype.val_injective⟩
  let t' : {q // q ∈ s} := ⟨t, by simp [s]⟩
  let U' (v : {q // q ∈ s} → Bool) := U (overwrite w v fun _ => false)
  have read (v : {q // q ∈ s} → Bool) {q : Q} (hq : q ∈ controls) :
      overwrite w v (fun _ => false) q = v ⟨q, by simp [s, hq]⟩ := overwrite_apply w v _ ⟨q, _⟩
  have : onQubit t U = onWires w (onQubit t' U') := ext_ket fun x => funext fun z => by
    rw [onWires_mulVec, onQubit_mulVec, onQubit_mulVec, show U' (z ∘ w) = U z from reads _ _ fun q hq => read _ hq]
    simp only [overwrite_update]; rfl
  rw [this]
  refine isGate_onWires ?_ w (isUnitary_onQubit (fun v c => reads _ _ fun q hq => ?_) fun _ => hU _)
  · rw [Fintype.card_coe]
    exact (List.toFinset_card_le _).trans (Nat.succ_le_succ few)
  · rw [read _ hq, read _ hq]
    exact update_of_ne (fun h => ht (by rwa [← show q = t from congrArg Subtype.val h])) _ _

/-- So is flipping a qubit under a condition on at most two others. -/
theorem isGate_flipIf {t : Q} {f : (Q → Bool) → Bool} (controls : List Q) (few : controls.length ≤ 2) (ht : t ∉ controls)
    (reads : ∀ z z', (∀ q ∈ controls, z q = z' q) → f z = f z') : IsGate (basisMap (flipIf t f)) := by
  have flip : Involutive (flipIf t f) :=
    flipIf_involutive fun z v => reads _ _ fun q hq => update_of_ne (fun h : q = t => ht (h ▸ hq)) _ _
  have : basisMap (flipIf t f) = onQubit t fun z => basisMap (xor · (f z)) := ext_ket fun x => funext fun z => by
    rw [basisMap_mulVec_of_involutive flip, onQubit_mulVec]
    cases h : z t <;> cases h' : f z <;> simp [flipIf, basisMap_apply, h, h']
  rw [this]
  exact isGate_onQubit controls few ht (fun z z' h => by rw [reads z z' h]) fun z =>
    isIsometry_basisMap fun x y h => by simpa using h

/-- The change of sign of the states in which the qubit `t` is 1. -/
def signFlip (t : Q) : Op (Q → Bool) := diagonal fun z => if z t then -1 else 1

theorem isGate_signFlip (t : Q) : IsGate (signFlip t) := by
  let w : Unit ↪ Q := ⟨fun _ => t, fun _ _ _ => rfl⟩
  rw [show signFlip t = onWires w (diagonal fun v => if v () then -1 else 1) by rw [onWires_diagonal]; rfl]
  exact isGate_onWires (by simp) w (isUnitary_diagonal fun v => by split_ifs <;> simp)

/-! ## Reflections of one qubit -/

theorem reflection_apply (u : ℝ) (y x : Bool) :
    reflection u y x = ((2 * (if y then u else 1) * (if x then u else 1) / (1 + u ^ 2) - if y = x then 1 else 0 : ℝ) : ℂ) := by
  cases y <;> cases x <;> simp [reflection, ketbra_apply] <;> ring

theorem conjTranspose_reflection (u : ℝ) : (reflection u)ᴴ = reflection u := by
  ext y x
  rw [conjTranspose_apply, reflection_apply, reflection_apply]
  refine (Complex.conj_ofReal _).trans (congrArg _ ?_)
  cases y <;> cases x <;> simp

theorem reflection_mul_self (u : ℝ) : reflection u * reflection u = 1 := by
  have : (1 + u ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + u ^ 2 : ℝ) ≠ 0)
  ext y x
  cases y <;> cases x <;> simp [Matrix.mul_apply, reflection_apply] <;> field_simp <;> ring

theorem isUnitary_reflection (u : ℝ) : IsUnitary (reflection u) := by
  rw [IsUnitary, IsIsometry, conjTranspose_reflection, reflection_mul_self]

end OneWayToHiding
