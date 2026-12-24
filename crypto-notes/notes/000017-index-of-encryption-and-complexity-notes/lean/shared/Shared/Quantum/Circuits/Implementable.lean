import Shared.Quantum.Circuits.Basic

/-! # Operators that have small circuits

The circuits may use ancillas, which start and end in |0⟩ and so can be used again by the next circuit. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

/-! ## Clean ancillas -/

theorem inputState_eq {κ : Type} (x : ι → Bool) (σ : Ket (κ → Bool)) : inputState x σ = sideBySide (ket x) σ := rfl

theorem inputState_zeros (x : ι → Bool) : inputState x (zeros : Ket (κ → Bool)) = ket (Sum.elim x fun _ => false) :=
  sideBySide_ket _ _

theorem sideBySide_zeros : sideBySide (zeros : Ket (ι → Bool)) (zeros : Ket (κ → Bool)) = zeros :=
  (sideBySide_ket _ _).trans (congrArg ket (by ext (_ | _) <;> rfl))

/-- The state |0…0⟩ is a column of the identity matrix. -/
theorem zeros_eq_one_apply (y : ι → Bool) : zeros y = (1 : Op (ι → Bool)) y fun _ => false := ket_apply _ _

theorem zeros_comp_equiv (e : κ ≃ ι) (y : ι → Bool) : zeros (y ∘ e) = zeros y := by
  rw [zeros_eq_one_apply, zeros_eq_one_apply, ← onWires_one e.toEmbedding, onWires_equiv_apply]; rfl

variable [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ]

theorem isState_zeros : IsState (zeros : Ket (ι → Bool)) := isState_ket _

section Implements
variable {V V' : Op (ι ⊕ κ → Bool)} {U U' : Op (ι → Bool)}

theorem implements_iff : Implements V U ↔ ∀ y b x, V (Sum.elim y b) (Sum.elim x fun _ => false) = U y x * zeros b := by
  simp only [Implements, inputState_zeros, mulVec_ket]
  exact ⟨fun h y b x => congrFun (h x) (Sum.elim y b), fun h x => funext fun z => by rw [← h, Sum.elim_comp_inl_inr]⟩

theorem implements_iff_mulVec : Implements V U ↔ ∀ ψ, V *ᵥ sideBySide ψ zeros = sideBySide (U *ᵥ ψ) zeros := by
  refine ⟨fun h ψ => funext fun z => ?_, fun h x => by rw [inputState_eq, h, mulVec_ket]; rfl⟩
  have entry := implements_iff.1 h (z ∘ Sum.inl) (z ∘ Sum.inr)
  rw [Sum.elim_comp_inl_inr] at entry
  have expand : (V *ᵥ sideBySide ψ zeros) z = ∑ x, V z (Sum.elim x fun _ => false) * ψ x := by
    refine (sum_sumElim _).trans (sum_congr rfl fun x _ => ?_)
    rw [sum_eq_single (fun _ => false) (fun v _ hv => by simp [sideBySide, zeros, ket_of_ne hv]) (by simp)]
    simp [sideBySide, zeros]
  rw [expand]
  simp only [entry, sideBySide, mulVec, dotProduct, sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm ..

theorem Implements.mulVec_eq (h : Implements V U) (ψ : Ket (ι → Bool)) :
    V *ᵥ sideBySide ψ zeros = sideBySide (U *ᵥ ψ) zeros := implements_iff_mulVec.1 h ψ

theorem implements_basisMap {f : (ι → Bool) → ι → Bool}
    (h : ∀ x, V *ᵥ ket (Sum.elim x fun _ => false) = ket (Sum.elim (f x) fun _ => false)) : Implements V (basisMap f) :=
  fun x => by rw [inputState_zeros, h, ← sideBySide_ket]; exact funext fun z => congrArg (· * _) (ket_apply _ _)

theorem implements_onWires_inl (U : Op (ι → Bool)) : Implements (κ := κ) (onWires Embedding.inl U) U :=
  implements_iff_mulVec.2 fun ψ => onWires_inl_sideBySide U ψ zeros

theorem implements_one : Implements (1 : Op (ι ⊕ κ → Bool)) 1 := implements_iff_mulVec.2 fun ψ => by simp only [one_mulVec]

protected theorem Implements.mul (h : Implements V U) (h' : Implements V' U') : Implements (V * V') (U * U') :=
  implements_iff_mulVec.2 fun ψ => by rw [← mulVec_mulVec, ← mulVec_mulVec, h'.mulVec_eq, h.mulVec_eq]

theorem Implements.isUnitary (h : Implements V U) (hV : IsUnitary V) : IsUnitary U :=
  isIsometry_of_normSq fun ψ => by
    simpa only [h.mulVec_eq, normSq_sideBySide, isState_zeros.normSq_eq, mul_one] using hV.normSq_mulVec (sideBySide ψ zeros)

protected theorem Implements.conjTranspose (h : Implements V U) (hV : IsUnitary V) : Implements Vᴴ Uᴴ :=
  implements_iff_mulVec.2 fun ψ => by
    have back := h.mulVec_eq (Uᴴ *ᵥ ψ)
    rw [mulVec_mulVec, (h.isUnitary hV).mul_conjTranspose, one_mulVec] at back
    rw [← back, mulVec_mulVec, hV.conjTranspose_mul, one_mulVec]

/-- The qubits and the ancillas can be moved into larger registers. -/
theorem Implements.relabel (h : Implements V U) (w : ι ↪ ι') (u : κ ↪ κ') :
    Implements (onWires (w.sumMap u) V) (onWires w U) := by
  refine implements_iff.2 fun y b x => ?_
  have coe : ⇑(w.sumMap u) = Sum.map w u := rfl
  have agree : (∀ i, i ∉ Set.range (w.sumMap u) → Sum.elim y b i = Sum.elim x (fun _ => false) i) ↔
      (∀ i, i ∉ Set.range w → y i = x i) ∧ ∀ k, k ∉ Set.range u → b k = false := by simp [coe]
  have zero : zeros b = onWires u 1 b fun _ => false := by rw [onWires_one, zeros_eq_one_apply]
  rw [zero]
  by_cases hw : ∀ i, i ∉ Set.range w → y i = x i
  · by_cases hu : ∀ k, k ∉ Set.range u → b k = false
    · rw [onWires_of_agree _ V (agree.2 ⟨hw, hu⟩), onWires_of_agree w U hw, onWires_of_agree u 1 hu, coe,
        Sum.elim_comp_map, Sum.elim_comp_map]
      exact (implements_iff.1 h _ _ _).trans (congrArg _ (zeros_eq_one_apply _))
    · rw [onWires_of_not_agree _ V fun e => hu (agree.1 e).2, onWires_of_not_agree u 1 hu, mul_zero]
  · rw [onWires_of_not_agree _ V fun e => hw (agree.1 e).1, onWires_of_not_agree w U hw, zero_mul]

/-- Two sets of clean ancillas are one. -/
theorem Implements.trans {T : Op ((ι ⊕ κ) ⊕ μ → Bool)} (hT : Implements T V) (h : Implements V U) :
    Implements (onWires (Equiv.sumAssoc ι κ μ).toEmbedding T) U := by
  refine implements_iff.2 fun y b x => ?_
  have assoc (y : ι → Bool) (b : κ ⊕ μ → Bool) :
      Sum.elim y b ∘ Equiv.sumAssoc ι κ μ = Sum.elim (Sum.elim y (b ∘ Sum.inl)) (b ∘ Sum.inr) := by
    ext ((_ | _) | _) <;> rfl
  rw [onWires_equiv_apply, assoc, assoc, ← sideBySide_zeros, sideBySide, ← mul_assoc, ← implements_iff.1 h]
  exact implements_iff.1 hT _ _ _

end Implements

/-! ## Circuits with clean ancillas -/

/-- `U` has a circuit over `G` with at most `s` gates, `a` clean ancillas and depth at most `d`. -/
def Implementable (G : Set QGate) (U : Op (ι → Bool)) (s a d : ℕ) : Prop :=
  ∃ C : QCircuit G (ι ⊕ Fin a), C.length ≤ s ∧ C.DepthAtMost d ∧ Implements C.op U

variable {G G' : Set QGate} {U U' : Op (ι → Bool)} {s s' a a' d d' : ℕ}

theorem Implementable.of_circuit (C : QCircuit G (ι ⊕ κ)) (h : Implements C.op U) (hs : C.length ≤ s)
    (ha : Fintype.card κ ≤ a) (hd : C.DepthAtMost d) : Implementable G U s a d := by
  obtain ⟨u⟩ : Nonempty (κ ↪ Fin a) := Embedding.nonempty_of_card_le (by simpa using ha)
  refine ⟨C.relabel ((Embedding.refl ι).sumMap u), by simpa using hs, hd.relabel _, ?_⟩
  simpa only [QCircuit.op_relabel, onWires_refl] using h.relabel (Embedding.refl ι) u

theorem QCircuit.implementable (C : QCircuit G ι) (hd : C.DepthAtMost d) : Implementable G C.op C.length a d :=
  ⟨C.relabel Embedding.inl, by simp, hd.relabel _, by rw [QCircuit.op_relabel]; exact implements_onWires_inl _⟩

namespace Implementable

theorem mono (h : Implementable G U s a d) (hs : s ≤ s') (ha : a ≤ a') (hd : d ≤ d') : Implementable G U s' a' d' :=
  let ⟨C, size, depth, h⟩ := h
  of_circuit C h (size.trans hs) (by simpa using ha) (depth.mono hd)

protected theorem congr (h : Implementable G U s a d) (e : U = U') : Implementable G U' s a d := e ▸ h

theorem of_subset (h : Implementable G U s a d) (sub : G ⊆ G') : Implementable G' U s a d :=
  let ⟨C, size, depth, h⟩ := h
  ⟨C.ofSubset sub, by simpa using size, depth.ofSubset sub, by rwa [QCircuit.op_ofSubset]⟩

/-- The depth is at most the number of gates. -/
theorem depth_le (h : Implementable G U s a d) : Implementable G U s a s :=
  let ⟨C, size, _, h⟩ := h
  ⟨C, size, C.depthAtMost_length.mono size, h⟩

theorem isUnitary (h : Implementable G U s a d) (hG : UnitaryGates G) : IsUnitary U :=
  let ⟨C, _, _, h⟩ := h
  h.isUnitary (C.isUnitary_op hG)

protected theorem one : Implementable G (1 : Op (ι → Bool)) s a d :=
  ⟨[], s.zero_le, (QCircuit.depthAtMost_length []).mono d.zero_le, implements_one⟩

/-- A single gate, on any qubits. -/
protected theorem gate {g : QGate} (hg : g ∈ G) (w : Fin g.arity ↪ ι) : Implementable G (onWires w g.matrix) 1 a 1 :=
  (QCircuit.implementable [(⟨g, hg, w⟩ : PlacedGate G ι)] (QCircuit.depthAtMost_length _)).congr (Matrix.one_mul _)

/-- In a product, the two circuits share their ancillas. -/
protected theorem mul (h : Implementable G U s a d) (h' : Implementable G U' s' a' d') :
    Implementable G (U * U') (s + s') (max a a') (d + d') := by
  obtain ⟨C, size, depth, h⟩ := h.mono le_rfl (le_max_left a a') le_rfl
  obtain ⟨C', size', depth', h'⟩ := h'.mono le_rfl (le_max_right a a') le_rfl
  exact ⟨C' ++ C, by rw [List.length_append]; omega, (depth'.append depth).mono (add_comm d' d).le,
    by rw [QCircuit.op_append]; exact h.mul h'⟩

theorem of_evolve {U : ℕ → Op (ι → Bool)} : ∀ {n : ℕ}, (∀ t < n, Implementable G (U t) s a d) →
    Implementable G (evolve U n) (n * s) a (n * d)
  | 0, _ => .one
  | n + 1, h => ((h n n.lt_succ_self).mul (of_evolve fun t ht => h t (Nat.lt_succ_of_lt ht))).mono
      (by rw [Nat.succ_mul, add_comm]) (max_self a).le (by rw [Nat.succ_mul, add_comm])

protected theorem pow (h : Implementable G U s a d) (n : ℕ) : Implementable G (U ^ n) (n * s) a (n * d) :=
  (of_evolve (U := fun _ => U) fun _ _ => h).congr (evolve_const U n)

/-- The same operator on some of the qubits of a larger register. -/
protected theorem onWires (h : Implementable G U s a d) (w : ι ↪ ι') : Implementable G (Quantum.onWires w U) s a d :=
  let ⟨C, size, depth, h⟩ := h
  ⟨C.relabel (w.sumMap (Embedding.refl _)), by simpa using size, depth.relabel _,
    by rw [QCircuit.op_relabel]; exact h.relabel _ _⟩

protected theorem conjTranspose (h : Implementable G U s a d) (hG : InvertibleGates G) : Implementable G Uᴴ s a d :=
  let ⟨C, size, depth, h⟩ := h
  ⟨C.inv hG, by simpa using size, depth.inv hG, by rw [QCircuit.op_inv]; exact h.conjTranspose (C.isUnitary_op hG.unitary)⟩

/-- Qubits that are returned to |0⟩ can be counted as ancillas. -/
theorem hide {V : Op (ι ⊕ κ → Bool)} (hV : Implementable G V s a d) (h : Implements V U) :
    Implementable G U s (Fintype.card κ + a) d :=
  let ⟨C, size, depth, hC⟩ := hV
  of_circuit (C.relabel (Equiv.sumAssoc ι κ (Fin a)).toEmbedding) (by rw [QCircuit.op_relabel]; exact hC.trans h)
    (by simpa using size) (by simp) (depth.relabel _)

/-- Operators on disjoint qubits run at the same time, with separate ancillas. -/
theorem mul_of_disjoint {V : Op (κ → Bool)} (h : Implementable G U s a d) (h' : Implementable G V s' a' d') (w : ι ↪ μ)
    (u : κ ↪ μ) (disjoint : ∀ i k, w i ≠ u k) :
    Implementable G (Quantum.onWires w U * Quantum.onWires u V) (s + s') (a + a') (max d d') := by
  obtain ⟨C, size, depth, h⟩ := h
  obtain ⟨C', size', depth', h'⟩ := h'
  have apart (k : κ ⊕ Fin a') (i : ι ⊕ Fin a) : Sum.map u Sum.inr k ≠ Sum.map w Sum.inl i := by
    rcases k with k | k <;> rcases i with i | i <;> simp [(disjoint _ _).symm]
  refine of_circuit (κ := Fin a ⊕ Fin a') (C'.relabel (u.sumMap Embedding.inr) ++ C.relabel (w.sumMap Embedding.inl)) ?_
    (by simp; omega) (by simp) (((depth'.mono (le_max_right d d')).relabel _).append_of_disjoint
      ((depth.mono (le_max_left d d')).relabel _) ?_)
  · rw [QCircuit.op_append, QCircuit.op_relabel, QCircuit.op_relabel]
    exact (h.relabel _ _).mul (h'.relabel _ _)
  · exact List.forall_mem_map.2 fun g _ => List.forall_mem_map.2 fun g' _ ⟨b, c, e⟩ => apart (g.wires b) (g'.wires c) e

end Implementable

end Shared.Quantum
