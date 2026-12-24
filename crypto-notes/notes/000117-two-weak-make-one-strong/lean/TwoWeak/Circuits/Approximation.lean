import TwoWeak.Circuits.Qubits
import TwoWeak.Definitions.Families

/-!
# Circuits with a small error

Errors add up when circuits are composed, and do not grow when a circuit is run on some qubits of a larger one. A circuit need not
return its ancillas to |0⟩, so each use of it gets fresh ones.
-/

noncomputable section
namespace TwoWeak
open Function Matrix Shared.Quantum
variable {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] {δ δ' : ℝ}

/-! ## Lengths -/

theorem norm₂_sideBySide (ψ : Ket (ι → Bool)) {χ : Ket (κ → Bool)} (unit : IsState χ) : ‖sideBySide ψ χ‖₂ = ‖ψ‖₂ := by
  rw [norm₂_eq_sqrt, normSq_sideBySide, unit.normSq_eq, mul_one, ← norm₂_eq_sqrt]

/-- A bound that holds for each value of the qubits outside `w` holds for the whole vector. -/
theorem norm₂_le_of_slices (w : κ ↪ ι) {φ ψ : Ket (ι → Bool)} (nonneg : 0 ≤ δ)
    (each : ∀ y, ‖fun v => φ (overwrite w v y)‖₂ ≤ δ * ‖fun v => ψ (overwrite w v y)‖₂) : ‖φ‖₂ ≤ δ * ‖ψ‖₂ := by
  have exchange : Involutive fun p : (ι → Bool) × (κ → Bool) => (overwrite w p.2 p.1, p.1 ∘ w) := fun p => by simp
  have total (ψ : Ket (ι → Bool)) : ∑ y, ‖fun v => ψ (overwrite w v y)‖₂ ^ 2 = Fintype.card (κ → Bool) * ‖ψ‖₂ ^ 2 := by
    have same := exchange.bijective.sum_comp fun p => ‖ψ p.1‖ ^ 2
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right] at same
    simp only [norm₂_sq]
    exact same.trans ((Finset.sum_const (normSq ψ)).trans (nsmul_eq_mul _ _))
  have sum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => pow_le_pow_left₀ (norm₂_nonneg _) (each y) 2
  simp only [mul_pow, ← Finset.mul_sum, total] at sum
  rw [mul_left_comm, ← mul_pow] at sum
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg nonneg (norm₂_nonneg ψ))
    (le_of_mul_le_mul_left sum (Nat.cast_pos.2 Fintype.card_pos))

/-! ## Ancillas that go from one state to another -/

/-- Up to an error `δ`, the operator `V` applies `U` to the qubits `ι` and takes the ancillas `κ` from `σ` to `χ`. -/
def Applies (δ : ℝ) (V : Op (ι ⊕ κ → Bool)) (U : Op (ι → Bool)) (σ χ : Ket (κ → Bool)) : Prop :=
  ∀ ψ, ‖V *ᵥ sideBySide ψ σ - sideBySide (U *ᵥ ψ) χ‖₂ ≤ δ * ‖sideBySide ψ σ‖₂

namespace Applies
variable {V V' : Op (ι ⊕ κ → Bool)} {U U' : Op (ι → Bool)} {σ τ χ : Ket (κ → Bool)}

protected theorem mul (h : Applies δ V U τ χ) (h' : Applies δ' V' U' σ τ) (hV : IsUnitary V) (hU' : IsUnitary U')
    (hσ : IsState σ) (hτ : IsState τ) : Applies (δ + δ') (V * V') (U * U') σ χ := fun ψ => by
  have first := h' ψ
  have second := h (U' *ᵥ ψ)
  rw [norm₂_sideBySide _ hτ, hU'.norm₂_mulVec, ← norm₂_sideBySide ψ hσ] at second
  refine (norm₂_triangle _ (V *ᵥ sideBySide (U' *ᵥ ψ) τ) _).trans ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub, hV.norm₂_mulVec]
  linarith

/-- The circuit is run on the qubits `w` and the ancillas `u`. The other ancillas hold the vector `rest`. -/
theorem relabel (h : Applies δ V U σ χ) (nonneg : 0 ≤ δ) (w : ι ↪ ι') (u : κ ↪ κ') {rest : Ket (κ' → Bool)}
    (elsewhere : ∀ v b, rest (overwrite u v b) = rest b) :
    Applies δ (onWires (w.sumMap u) V) (onWires w U) (fun b => σ (b ∘ u) * rest b) fun b => χ (b ∘ u) * rest b := fun ψ => by
  refine norm₂_le_of_slices (w.sumMap u) nonneg fun y => ?_
  have split (v : ι ⊕ κ → Bool) : overwrite (w.sumMap u) v y =
      Sum.elim (overwrite w (v ∘ .inl) (y ∘ .inl)) (overwrite u (v ∘ .inr) (y ∘ .inr)) := by
    refine ((eq_overwrite_iff ..).2 ⟨?_, funext (Sum.rec (overwrite_apply w _ _) (overwrite_apply u _ _))⟩).symm
    rintro (i | i) out
    exacts [overwrite_of_notMem w _ _ fun ⟨k, e⟩ => out ⟨.inl k, congrArg _ e⟩,
      overwrite_of_notMem u _ _ fun ⟨k, e⟩ => out ⟨.inr k, congrArg _ e⟩]
  have slice (φ : Ket (ι' → Bool)) (τ : Ket (κ → Bool)) :
      (fun v => sideBySide φ (fun b => τ (b ∘ u) * rest b) (overwrite (w.sumMap u) v y)) =
        sideBySide (rest (y ∘ .inr) • fun x => φ (overwrite w x (y ∘ .inl))) τ := by
    ext v
    simp only [split, sideBySide, Sum.elim_comp_inl, Sum.elim_comp_inr, overwrite_comp, elsewhere, Pi.smul_apply, smul_eq_mul]
    ring
  rw [slice]
  refine (congrArg l2Norm (funext fun v => ?_)).trans_le (h _)
  rw [Pi.sub_apply, onWires_mulVec, congrFun (slice _ χ) v]
  simp only [overwrite_overwrite, overwrite_comp, slice, onWires_mulVec, mulVec_smul, Pi.sub_apply]

end Applies

/-! ## Ancillas that start in |0⟩ -/

/-- `ImplementsWithin`, on named qubits and for vectors of any length. -/
def Approximates (δ : ℝ) (V : Op (ι ⊕ κ → Bool)) (U : Op (ι → Bool)) : Prop := ∃ χ, IsState χ ∧ Applies δ V U zeros χ

theorem approximates_iff {V : Op (ι ⊕ κ → Bool)} {U : Op (ι → Bool)} : Approximates δ V U ↔
    ∃ χ, IsState χ ∧ ∀ ψ, IsState ψ → ‖V *ᵥ sideBySide ψ zeros - sideBySide (U *ᵥ ψ) χ‖₂ ≤ δ := by
  simp only [Approximates, Applies, norm₂_sideBySide _ isState_zeros]
  refine exists_congr fun χ => and_congr_right fun _ => ⟨fun h ψ unit => by simpa [unit.norm₂_eq] using h ψ, fun h ψ => ?_⟩
  obtain ⟨φ, unit, scaled⟩ := exists_eq_smul_state ψ
  have smul (c : ℂ) (φ : Ket (ι → Bool)) (τ : Ket (κ → Bool)) : sideBySide (c • φ) τ = c • sideBySide φ τ :=
    funext fun _ => mul_assoc ..
  conv_lhs => rw [scaled, mulVec_smul, smul, smul, mulVec_smul, ← smul_sub, norm₂_smul]
  simpa [abs_of_nonneg (norm₂_nonneg ψ), mul_comm δ] using mul_le_mul_of_nonneg_left (h φ unit) (norm₂_nonneg ψ)

theorem implementsWithin_iff {a b : ℕ} {V : Op (Fin a ⊕ Fin b → Bool)} {U : Op (Block a)} :
    ImplementsWithin δ (onWires finSumFinEquiv.toEmbedding V) U ↔ Approximates δ V U := by
  have numbered (ψ : Ket (Block a)) (χ : Ket (Block b)) :
      tensor ψ χ ∘ halves = fun y => sideBySide ψ χ (y ∘ finSumFinEquiv) := rfl
  simp only [ImplementsWithin, approximates_iff, numbered, onWires_equiv_mulVec]
  refine exists_congr fun χ => and_congr_right fun _ => forall₂_congr fun ψ _ => ?_
  rw [← l2Norm_comp_equiv (V *ᵥ _ - _) (renameBits finSumFinEquiv)]
  rfl

namespace Approximates
variable {V : Op (ι ⊕ κ → Bool)} {V' : Op (ι ⊕ κ' → Bool)} {U U' : Op (ι → Bool)}

theorem of_implements (h : Implements V U) : Approximates 0 V U := ⟨zeros, isState_zeros, fun ψ => by simp [h.mulVec_eq]⟩

theorem nonneg (h : Approximates δ V U) : 0 ≤ δ :=
  let ⟨_, _, close⟩ := approximates_iff.1 h
  (norm₂_nonneg _).trans (close zeros isState_zeros)

theorem mono (h : Approximates δ V U) (le : δ ≤ δ') : Approximates δ' V U :=
  h.imp fun _ h => ⟨h.1, fun ψ => (h.2 ψ).trans (mul_le_mul_of_nonneg_right le (norm₂_nonneg _))⟩

theorem relabel (h : Approximates δ V U) (w : ι ↪ ι') (u : κ ↪ κ') :
    Approximates δ (onWires (w.sumMap u) V) (onWires w U) := by
  have ⟨χ, unit, close⟩ := h
  have padded (τ : Ket (κ → Bool)) : (fun b => τ (b ∘ u) * embedKet u (fun _ => false) 1 b) = embedKet u (fun _ => false) τ := by
    ext b
    simp only [embedKet, Pi.one_apply, mul_ite, mul_one, mul_zero]
    congr
  have blank : embedKet u (fun _ => false) zeros = zeros := funext fun b => by
    have one := congrFun₂ (onWires_one u) b fun _ => false
    simp only [embedKet, zeros_eq_one_apply]
    by_cases out : ∀ k, k ∉ Set.range u → b k = false
    exacts [(ite_eq_left out).trans ((onWires_of_agree u 1 out).symm.trans one),
      (ite_eq_right out).trans ((onWires_of_not_agree u 1 out).symm.trans one)]
  have length := outcomeProb_embedKet u (fun _ => false) χ fun _ => True
  rw [outcomeProb_true, outcomeProb_true] at length
  refine ⟨embedKet u (fun _ => false) χ, length.trans unit, ?_⟩
  rw [← blank, ← padded, ← padded χ]
  exact close.relabel h.nonneg w u fun v b => by
    simp +contextual only [embedKet, Pi.one_apply, overwrite_of_notMem, not_false_eq_true]

/-- First `V'` is run, and then `V`, each with its own ancillas. -/
protected theorem mul (h : Approximates δ V U) (h' : Approximates δ' V' U') (hV : IsUnitary V) (hU' : IsUnitary U') :
    Approximates (δ + δ')
      (onWires ((Embedding.refl ι).sumMap .inl) V * onWires ((Embedding.refl ι).sumMap .inr) V') (U * U') := by
  have ⟨χ, unit, close⟩ := h
  have ⟨χ', unit', close'⟩ := h'
  have first := close'.relabel h'.nonneg (.refl ι) (.inr : κ' ↪ κ ⊕ κ') (rest := fun b => zeros (b ∘ .inl))
    fun v b => by rw [overwrite_inr]; rfl
  have second := close.relabel h.nonneg (.refl ι) (.inl : κ ↪ κ ⊕ κ') (rest := fun b => χ' (b ∘ .inr))
    fun v b => by rw [overwrite_inl]; rfl
  simp only [onWires_refl, mul_comm _ (zeros (_ ∘ Sum.inl))] at first second
  refine ⟨sideBySide χ χ', unit.sideBySide unit', ?_⟩
  rw [← sideBySide_zeros]
  exact second.mul first (hV.onWires _) hU' (isState_zeros.sideBySide isState_zeros) (isState_zeros.sideBySide unit')

/-- Two sets of ancillas are one. -/
protected theorem trans {T : Op ((ι ⊕ κ) ⊕ κ' → Bool)} (hT : Approximates δ T V) (h : Approximates δ' V U) :
    Approximates (δ + δ') (onWires (Equiv.sumAssoc ι κ κ').toEmbedding T) U := by
  obtain ⟨χ', unit', outer⟩ := approximates_iff.1 hT
  obtain ⟨χ, unit, inner⟩ := approximates_iff.1 h
  refine approximates_iff.2 ⟨sideBySide χ χ', unit.sideBySide unit', fun ψ hψ => ?_⟩
  have assoc (φ : Ket (ι → Bool)) (τ : Ket (κ → Bool)) (τ' : Ket (κ' → Bool)) :
      sideBySide φ (sideBySide τ τ') = fun y => sideBySide (sideBySide φ τ) τ' (y ∘ Equiv.sumAssoc ι κ κ') :=
    funext fun _ => (mul_assoc ..).symm
  have sub (φ φ' : Ket (ι ⊕ κ → Bool)) : sideBySide φ χ' - sideBySide φ' χ' = sideBySide (φ - φ') χ' :=
    funext fun _ => (sub_mul ..).symm
  rw [← sideBySide_zeros, assoc, assoc, onWires_equiv_mulVec]
  refine (l2Norm_comp_equiv (T *ᵥ _ - sideBySide _ χ') (renameBits (Equiv.sumAssoc ι κ κ'))).trans_le ?_
  refine (norm₂_triangle _ _ _).trans (add_le_add (outer _ (hψ.sideBySide isState_zeros)) ?_)
  rw [sub, norm₂_sideBySide _ unit']
  exact inner ψ hψ

/-- The error bounds the change in the probability of any event. -/
theorem abs_outcomeProb_sub_le (h : Approximates δ V U) (hV : IsUnitary V) (hU : IsUnitary U) {ψ : Ket (ι → Bool)}
    (hψ : IsState ψ) (E : (ι → Bool) → Prop) :
    |(outcomeProb (V *ᵥ sideBySide ψ zeros) fun z => E (z ∘ .inl)) - outcomeProb (U *ᵥ ψ) E| ≤ δ := by
  obtain ⟨χ, unit, close⟩ := approximates_iff.1 h
  rw [← outcomeProb_sideBySide_left (U *ᵥ ψ) unit]
  exact (Shared.Quantum.abs_outcomeProb_sub_le (hV.isState_mulVec (hψ.sideBySide isState_zeros))
    ((hU.isState_mulVec hψ).sideBySide unit) _).trans (close ψ hψ)

end Approximates

end TwoWeak
