import Shared.Quantum.Circuits.Basic

/-! # Operators with few gates

Gate counts add under products and do not change when a circuit is moved into a larger register. A Boolean gate is one
reversible gate on three qubits, and a string is copied with one gate for each bit. -/

noncomputable section
namespace Superlinear.Quantum
open Shared.Quantum Matrix Function

variable {ι κ ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] {k s t : ℕ}

/-- `U` is a product of at most `s` unitaries, each on at most `k` qubits. -/
def HasGates (k : ℕ) (U : Op (ι → Bool)) (s : ℕ) : Prop := ∃ C : QCircuit (gatesOn k) ι, C.length ≤ s ∧ C.op = U

theorem HasGates.one : HasGates k (1 : Op (ι → Bool)) s := ⟨[], Nat.zero_le s, rfl⟩

theorem HasGates.mono {U : Op (ι → Bool)} (h : HasGates k U s) (hs : s ≤ t) : HasGates k U t :=
  h.imp fun _ hC => ⟨hC.1.trans hs, hC.2⟩

theorem HasGates.mul {U V : Op (ι → Bool)} (hV : HasGates k V t) (hU : HasGates k U s) :
    HasGates k (V * U) (s + t) := by
  obtain ⟨C, hC, rfl⟩ := hU
  obtain ⟨D, hD, rfl⟩ := hV
  exact ⟨C ++ D, by rw [List.length_append]; omega, C.op_append D⟩

/-- A unitary on at most `k` qubits is one gate. -/
theorem hasGates_onWires (w : κ ↪ ι) (small : Fintype.card κ ≤ k) {U : Op (κ → Bool)} (hU : IsUnitary U) :
    HasGates k (onWires w U) 1 := by
  let e := Fintype.equivFin κ
  have same : e.toEmbedding.trans (e.symm.toEmbedding.trans w) = w :=
    Embedding.ext fun i => congrArg w (e.symm_apply_apply i)
  refine ⟨[⟨⟨_, onWires e.toEmbedding U⟩, ⟨small, hU.onWires _⟩, e.symm.toEmbedding.trans w⟩], le_rfl, ?_⟩
  exact (Matrix.one_mul _).trans ((onWires_onWires _ _ U).trans (by rw [same]))

theorem hasGates_op {G : Set QGate} (hG : G ⊆ gatesOn k) (C : QCircuit G ι) : HasGates k C.op C.length :=
  ⟨C.ofSubset hG, (C.length_ofSubset hG).le, C.op_ofSubset hG⟩

theorem HasGates.embed {U : Op (κ → Bool)} (h : HasGates k U s) (w : κ ↪ ι) : HasGates k (onWires w U) s := by
  obtain ⟨C, hC, rfl⟩ := h
  exact ⟨C.relabel w, (C.length_relabel w).trans_le hC, C.op_relabel w⟩

/-- A circuit of small gates, run on some qubits of a larger register. -/
theorem hasGates_onWires_op {G : Set QGate} (hG : G ⊆ gatesOn k) (w : κ ↪ ι) (C : QCircuit G κ) :
    HasGates k (onWires w C.op) C.length :=
  (hasGates_op hG C).embed w

/-! ## Reversible Boolean gates -/

/-- Adds the value of a Boolean gate on the bits `i` and `j` to the bit `target`. -/
def toggle (op : Bool → Bool → Bool) (i j target : ι) (z : ι → Bool) : ι → Bool :=
  update z target (xor (z target) (op (z i) (z j)))

omit [Fintype ι] in
theorem toggle_involutive (op : Bool → Bool → Bool) {i j target : ι} (hi : i ≠ target) (hj : j ≠ target) :
    Involutive (toggle op i j target) := fun z => by
  funext l
  by_cases h : l = target <;> simp [toggle, update_apply, hi, hj, h]

/-- One gate on three qubits applies `toggle`. -/
theorem exists_toggle (hk : 3 ≤ k) (op : Bool → Bool → Bool) {i j target : ι} (hi : i ≠ target) (hj : j ≠ target) :
    ∃ W : Op (ι → Bool), HasGates k W 1 ∧ ∀ ψ z, (W *ᵥ ψ) z = ψ (toggle op i j target z) := by
  obtain ⟨S, small, iS, jS, targetS⟩ : ∃ S : Finset ι, S.card ≤ 3 ∧ i ∈ S ∧ j ∈ S ∧ target ∈ S :=
    ⟨{i, j, target}, Finset.card_le_three, by simp⟩
  let w : S ↪ ι := Embedding.subtype _
  have reversible : Involutive (toggle op (⟨i, iS⟩ : S) ⟨j, jS⟩ ⟨target, targetS⟩) :=
    toggle_involutive op (fun h => hi (congrArg Subtype.val h)) fun h => hj (congrArg Subtype.val h)
  refine ⟨_, hasGates_onWires w (by rw [Fintype.card_coe]; omega) (isIsometry_basisMap reversible.injective),
    fun ψ z => ?_⟩
  rw [onWires_mulVec, basisMap_mulVec_of_involutive reversible]
  exact congrArg ψ (overwrite_update w z _ _)

/-- One gate for each `i ∈ S` adds the bit `source i` of the first register to the bit `i` of the second. -/
theorem exists_copy (hk : 3 ≤ k) (source : κ → ι) (S : Finset κ) :
    ∃ W : Op (ι ⊕ κ ⊕ ρ → Bool), HasGates k W S.card ∧ ∀ ψ z, (W *ᵥ ψ) z =
      ψ (Sum.elim (z ∘ .inl)
        (Sum.elim (fun i => xor (z (.inr (.inl i))) (decide (i ∈ S) && z (.inl (source i)))) (z ∘ .inr ∘ .inr))) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, .one, fun ψ z => ?_⟩
    rw [one_mulVec]
    refine congrArg ψ (funext ?_)
    rintro (l | l | l) <;> simp
  | insert i S hi ih =>
    obtain ⟨W, gatesW, actsW⟩ := ih
    obtain ⟨V, gatesV, actsV⟩ := exists_toggle (ι := ι ⊕ κ ⊕ ρ) hk (fun b _ => b)
      (i := .inl (source i)) (j := .inl (source i)) (target := .inr (.inl i)) (by simp) (by simp)
    refine ⟨V * W, by rw [Finset.card_insert_of_notMem hi]; exact gatesV.mul gatesW, fun ψ z => ?_⟩
    rw [← mulVec_mulVec, actsV, actsW]
    refine congrArg ψ (funext ?_)
    rintro (l | l | l)
    · simp [toggle, update_apply]
    · by_cases h : l = i <;> simp [toggle, update_apply, h, hi]
    · simp [toggle, update_apply]

end Superlinear.Quantum
