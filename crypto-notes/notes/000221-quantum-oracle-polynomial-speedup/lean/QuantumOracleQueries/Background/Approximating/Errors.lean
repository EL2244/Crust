import Shared.Quantum.Circuits.Measuring

/-!
# Errors in quantum circuits add up

A circuit with ancillas may apply an operator only approximately. Its error does not grow when more qubits are present, even
if they are entangled with its own, and the errors of circuits that follow one another add up.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Shared.Quantum

variable {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] {δ δ' : ℝ}

/-! ## Slices of a state -/

/-- The amplitudes of `ψ` on the strings that agree with `y` outside the qubits `w`. -/
def ketSlice (w : κ ↪ ι) (ψ : Ket (ι → Bool)) (y : ι → Bool) : Ket (κ → Bool) := fun v => ψ (overwrite w v y)

/-- An operator on the qubits `w` acts on each slice separately. -/
theorem ketSlice_onWires (w : κ ↪ ι) (U : Op (κ → Bool)) (ψ : Ket (ι → Bool)) (y : ι → Bool) :
    ketSlice w (onWires w U *ᵥ ψ) y = U *ᵥ ketSlice w ψ y := by
  ext v
  rw [ketSlice, onWires_mulVec, overwrite_comp]
  simp only [overwrite_overwrite]
  rfl

/-- Together, the slices contain each amplitude equally often. -/
theorem sum_normSq_ketSlice (w : κ ↪ ι) (ψ : Ket (ι → Bool)) :
    ∑ y, normSq (ketSlice w ψ y) = Fintype.card (κ → Bool) * normSq ψ := by
  have swap : Involutive fun p : (ι → Bool) × (κ → Bool) => (overwrite w p.2 p.1, p.1 ∘ w) := fun p => by simp
  have same := Equiv.sum_comp swap.toPerm fun p => ‖ψ p.1‖ ^ 2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at same
  exact same.trans (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, normSq, Finset.mul_sum])

/-- So lengths can be compared slice by slice. -/
theorem norm₂_le_of_slices (w : κ ↪ ι) {φ ψ : Ket (ι → Bool)} (hδ : 0 ≤ δ)
    (h : ∀ y, ‖ketSlice w φ y‖₂ ≤ δ * ‖ketSlice w ψ y‖₂) : ‖φ‖₂ ≤ δ * ‖ψ‖₂ := by
  have squares := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => pow_le_pow_left₀ (norm₂_nonneg _) (h y) 2
  simp only [mul_pow, norm₂_sq, ← Finset.mul_sum, sum_normSq_ketSlice] at squares
  rw [mul_left_comm] at squares
  simpa only [Real.sqrt_sq hδ] using norm₂_le_sqrt_mul (le_of_mul_le_mul_left squares (Nat.cast_pos.2 Fintype.card_pos))

theorem norm₂_sideBySide_zeros (ψ : Ket (ι → Bool)) : ‖sideBySide ψ (zeros : Ket (κ → Bool))‖₂ = ‖ψ‖₂ := by
  rw [norm₂_eq_sqrt, norm₂_eq_sqrt, normSq_sideBySide, isState_zeros.normSq_eq, mul_one]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype ι'] [DecidableEq ι'] [DecidableEq κ'] in
/-- If the ancillas of a state are in `|0⟩`, so are those of its slices. -/
theorem ketSlice_sideBySide_zeros (w : ι ↪ ι') (u : κ ↪ κ') (ψ : Ket (ι' → Bool)) (y : ι' ⊕ κ' → Bool) :
    ∃ χ, ketSlice (w.sumMap u) (sideBySide ψ zeros) y = sideBySide χ zeros := by
  refine ⟨fun x => ketSlice (w.sumMap u) (sideBySide ψ zeros) y (Sum.elim x fun _ => false), funext fun z => ?_⟩
  by_cases clean : z ∘ Sum.inr = fun _ => false
  · have one : zeros (z ∘ Sum.inr) = 1 := clean ▸ ket_self _
    rw [sideBySide, one, mul_one, ← clean, Sum.elim_comp_inl_inr]
  · have dirty : overwrite (w.sumMap u) z y ∘ Sum.inr ≠ fun _ => false := fun h =>
      clean (funext fun k => (overwrite_apply (w.sumMap u) z y (.inr k)).symm.trans (congrFun h (u k)))
    simp only [ketSlice, sideBySide, zeros, ket_of_ne clean, ket_of_ne dirty, mul_zero]

/-! ## Approximate implementations -/

/-- With ancillas that start in `|0⟩`, the operator `V` applies `U` up to an error `δ`. -/
def ImplementsWithin (δ : ℝ) (V : Op (ι ⊕ κ → Bool)) (U : Op (ι → Bool)) : Prop :=
  ∀ ψ, ‖V *ᵥ sideBySide ψ zeros - sideBySide (U *ᵥ ψ) zeros‖₂ ≤ δ * ‖ψ‖₂

namespace ImplementsWithin
variable {V V' : Op (ι ⊕ κ → Bool)} {U U' : Op (ι → Bool)}

theorem of_implements (h : Implements V U) : ImplementsWithin 0 V U := fun ψ => by
  rw [h.mulVec_eq, sub_self, norm₂_zero, zero_mul]

theorem nonneg (h : ImplementsWithin δ V U) : 0 ≤ δ := by
  simpa only [isState_zeros.norm₂_eq, mul_one] using (norm₂_nonneg _).trans (h zeros)

theorem mono (h : ImplementsWithin δ V U) (le : δ ≤ δ') : ImplementsWithin δ' V U := fun ψ =>
  (h ψ).trans (mul_le_mul_of_nonneg_right le (norm₂_nonneg ψ))

/-- The qubits and the ancillas can be moved into larger registers. -/
theorem relabel (h : ImplementsWithin δ V U) (w : ι ↪ ι') (u : κ ↪ κ') :
    ImplementsWithin δ (onWires (w.sumMap u) V) (onWires w U) := fun ψ => by
  rw [← ((implements_onWires_inl U).relabel w u).mulVec_eq, ← norm₂_sideBySide_zeros (κ := κ') ψ]
  refine norm₂_le_of_slices (w.sumMap u) h.nonneg fun y => ?_
  obtain ⟨χ, clean⟩ := ketSlice_sideBySide_zeros w u ψ y
  have slice_sub (φ φ' : Ket (ι' ⊕ κ' → Bool)) :
      ketSlice (w.sumMap u) (φ - φ') y = ketSlice (w.sumMap u) φ y - ketSlice (w.sumMap u) φ' y := rfl
  rw [slice_sub, ketSlice_onWires, ketSlice_onWires, clean, onWires_inl_sideBySide, norm₂_sideBySide_zeros]
  exact h χ

/-- The errors of two circuits add up. -/
protected theorem mul (h : ImplementsWithin δ V U) (h' : ImplementsWithin δ' V' U') (hV : IsUnitary V) (hU' : IsUnitary U') :
    ImplementsWithin (δ' + δ) (V * V') (U * U') := fun ψ => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, add_mul]
  refine (norm₂_triangle _ (V *ᵥ sideBySide (U' *ᵥ ψ) zeros) _).trans (add_le_add ?_ ?_)
  · rw [← mulVec_sub, hV.norm₂_mulVec]
    exact h' ψ
  · rw [← hU'.norm₂_mulVec ψ]
    exact h _

/-- So do the errors of many. -/
protected theorem evolve {V : ℕ → Op (ι ⊕ κ → Bool)} {U : ℕ → Op (ι → Bool)} (hV : ∀ t, IsUnitary (V t))
    (hU : ∀ t, IsUnitary (U t)) {n : ℕ} (h : ∀ t < n, ImplementsWithin δ (V t) (U t)) :
    ImplementsWithin (n * δ) (evolve V n) (evolve U n) := by
  induction n with
  | zero => exact (of_implements implements_one).mono (by simp)
  | succ n ih =>
    exact ((h n n.lt_succ_self).mul (ih fun t ht => h t (by omega)) (hV n) (isUnitary_evolve hU n)).mono
      (by push_cast; linarith)

/-- The error bounds the change in the probability of any outcome. -/
theorem abs_outcomeProb_sub_le (h : ImplementsWithin δ V U) (hV : IsUnitary V) (hU : IsUnitary U) {ψ : Ket (ι → Bool)}
    (hψ : IsState ψ) (E : (ι → Bool) → Prop) :
    |outcomeProb (V *ᵥ sideBySide ψ zeros) (fun z => E (z ∘ Sum.inl)) - outcomeProb (U *ᵥ ψ) E| ≤ δ := by
  rw [← outcomeProb_sideBySide_left (U *ᵥ ψ) (isState_zeros (ι := κ)) E]
  refine (Shared.Quantum.abs_outcomeProb_sub_le (hV.isState_mulVec (hψ.sideBySide isState_zeros))
    ((hU.isState_mulVec hψ).sideBySide isState_zeros) _).trans ?_
  simpa only [hψ.norm₂_eq, mul_one] using h ψ

end ImplementsWithin
end QuantumOracleQueries
