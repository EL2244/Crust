import Shared.Quantum.Operators
import Shared.Quantum.Definitions.CompressedOracle

/-! # Operators on one cell of a table, and the compression of a cell -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function

/-! ## One cell of a table -/

section Cells
variable {X C : Type} [Fintype X] [DecidableEq X] [DecidableEq C]

theorem onCell_eq_tensorPi (x : X) (U : Op C) : onCell x U = tensorPi fun z => if z = x then U else 1 := by
  ext D' D
  rw [tensorPi_apply, onCell, of_apply]
  split_ifs with h
  · rw [prod_eq_single x (fun z _ hz => by rw [ite_eq_right hz, h z hz, one_apply_eq]) (by simp), ite_eq_left rfl]
  · push Not at h
    obtain ⟨z, hz, ne⟩ := h
    exact (prod_eq_zero (mem_univ z) (by rw [ite_eq_right hz, one_apply_ne ne])).symm

@[simp] theorem onCell_one (x : X) : onCell x (1 : Op C) = 1 := by simp [onCell_eq_tensorPi]

theorem conjTranspose_onCell (x : X) (U : Op C) : (onCell x U)ᴴ = onCell x Uᴴ := by
  simp only [onCell_eq_tensorPi, conjTranspose_tensorPi]
  exact congrArg tensorPi (funext fun z => by split_ifs <;> simp)

variable [Fintype C]

theorem onCell_mul (x : X) (U V : Op C) : onCell x U * onCell x V = onCell x (U * V) := by
  simp only [onCell_eq_tensorPi, tensorPi_mul]
  exact congrArg tensorPi (funext fun z => by split_ifs <;> simp)

theorem onCell_comm {x x' : X} (h : x ≠ x') (U V : Op C) : onCell x U * onCell x' V = onCell x' V * onCell x U := by
  simp only [onCell_eq_tensorPi, tensorPi_mul]
  exact congrArg tensorPi (funext fun z => by by_cases hz : z = x <;> simp [hz, h])

theorem IsIsometry.onCell {U : Op C} (h : IsIsometry U) (x : X) : IsUnitary (onCell x U) := by
  rw [IsUnitary, IsIsometry, conjTranspose_onCell, onCell_mul, h.conjTranspose_mul, onCell_one]

theorem onCell_mulVec (x : X) (U : Op C) (ψ : Ket (X → C)) (D : X → C) :
    (onCell x U *ᵥ ψ) D = (U *ᵥ fun c => ψ (update D x c)) (D x) := by
  have entry (D' : X → C) : onCell x U D D' = ∑ c, if D' = update D x c then U (D x) c else 0 := by
    rw [sum_eq_single (D' x) (fun c _ hc => ite_eq_right fun e => hc (by simp [e])) (by simp), onCell, of_apply]
    by_cases h : ∀ z, z ≠ x → D z = D' z
    · rw [ite_eq_left h, ite_eq_left (eq_update_iff.2 ⟨rfl, fun z hz => (h z hz).symm⟩)]
    · rw [ite_eq_right h, ite_eq_right fun e => h fun z hz => ((eq_update_iff.1 e).2 z hz).symm]
  simp only [mulVec, dotProduct, entry, sum_mul]
  rw [sum_comm]; simp

/-- With the other cells fixed, `onCell x U` is `U`. -/
theorem onCell_mulVec_update (x : X) (U : Op C) (ψ : Ket (X → C)) (D : X → C) (c : C) :
    (onCell x U *ᵥ ψ) (update D x c) = (U *ᵥ fun c => ψ (update D x c)) c := by
  simp only [onCell_mulVec, update_idem, update_self]

theorem exists_of_onCell_mulVec_ne_zero {x : X} {U : Op C} {ψ : Ket (X → C)} {D : X → C} (h : (onCell x U *ᵥ ψ) D ≠ 0) :
    ∃ c, ψ (update D x c) ≠ 0 := by
  contrapose! h
  rw [onCell_mulVec]; simp [mulVec, dotProduct, h]

omit [DecidableEq C] in
theorem sum_normSq_update (x : X) (ψ : Ket (X → C)) :
    ∑ D, normSq (fun c => ψ (update D x c)) = Fintype.card C * normSq ψ := by
  let swap (p : (X → C) × C) : (X → C) × C := (update p.1 x p.2, p.1 x)
  have inv (p) : swap (swap p) = p := by simp [swap]
  have := Equiv.sum_comp ⟨swap, swap, inv, inv⟩ fun p => ‖ψ p.1‖ ^ 2
  simpa [normSq, Fintype.sum_prod_type, swap, mul_sum] using this

omit [DecidableEq C] in
/-- A bound that holds for each content of the other cells holds for the whole table. -/
theorem normSq_le_of_update [Nonempty C] (x : X) {φ ψ : Ket (X → C)} {k : ℝ}
    (h : ∀ D, normSq (fun c => φ (update D x c)) ≤ k * normSq fun c => ψ (update D x c)) : normSq φ ≤ k * normSq ψ := by
  have := sum_le_sum (s := univ) fun D _ => h D
  rw [← mul_sum, sum_normSq_update, sum_normSq_update, mul_left_comm] at this
  exact le_of_mul_le_mul_left this (Nat.cast_pos.2 Fintype.card_pos)

end Cells

/-! ## The reflection 1 − |d⟩⟨d| -/

section Reflection
variable {ι : Type} [Fintype ι]

/-- A projector nearly commutes with |d⟩⟨d| if `d` lies almost entirely inside it or almost entirely outside it. -/
theorem normSq_commutator_ketbra_le {P : Op ι} (hP : IsStarProjection P) (d ψ : Ket ι) :
    normSq (P *ᵥ ketbra d d *ᵥ ψ - ketbra d d *ᵥ P *ᵥ ψ) ≤ normSq (P *ᵥ d) * normSq (d - P *ᵥ d) * normSq ψ := by
  have move (φ χ : Ket ι) : braket (P *ᵥ φ) χ = braket φ (P *ᵥ χ) := by rw [braket_mulVec_left, hP.isHermitian.eq]
  have twice (χ : Ket ι) : P *ᵥ P *ᵥ χ = P *ᵥ χ := by rw [mulVec_mulVec, hP.mul_self]
  have split : P *ᵥ ketbra d d *ᵥ ψ - ketbra d d *ᵥ P *ᵥ ψ =
      braket (d - P *ᵥ d) (ψ - P *ᵥ ψ) • P *ᵥ d - braket (P *ᵥ d) (P *ᵥ ψ) • (d - P *ᵥ d) := by
    simp only [ketbra_mulVec, mulVec_smul, braket_sub_left, braket_sub_right, move, twice]
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have orthogonal : braket (P *ᵥ d) (d - P *ᵥ d) = 0 := by rw [move, mulVec_sub, twice, sub_self, braket_zero_right]
  have schwarz (φ χ : Ket ι) : ‖braket φ χ‖ ^ 2 ≤ normSq φ * normSq χ := by
    rw [← norm₂_sq, ← norm₂_sq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_braket_le φ χ) 2
  rw [split, normSq_sub (_ • _), braket_smul_left, braket_smul_right, orthogonal, normSq_smul, normSq_smul,
    ← normSq_projection_add hP ψ, mul_zero, mul_zero, Complex.zero_re]
  linarith [mul_le_mul_of_nonneg_right (schwarz (d - P *ᵥ d) (ψ - P *ᵥ ψ)) (normSq_nonneg (P *ᵥ d)),
    mul_le_mul_of_nonneg_right (schwarz (P *ᵥ d) (P *ᵥ ψ)) (normSq_nonneg (d - P *ᵥ d))]

variable [DecidableEq ι]

theorem one_sub_ketbra_mul_self {d : Ket ι} (h : normSq d = 2) : (1 - ketbra d d) * (1 - ketbra d d) = 1 := by
  refine ext_ket fun i => ?_
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, ketbra_mulVec, braket_sub_right, braket_smul_right, braket_self, h]
  ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- If ‖d‖² = 2 and ‖Pd‖² = p, then the commutator of `P` with the reflection has norm at most √(p(2 − p)). -/
theorem normSq_commutator_one_sub_ketbra_le {P : Op ι} (hP : IsStarProjection P) {d : Ket ι} (hd : normSq d = 2) (ψ : Ket ι) :
    normSq (P *ᵥ (1 - ketbra d d) *ᵥ ψ - (1 - ketbra d d) *ᵥ P *ᵥ ψ) ≤ normSq (P *ᵥ d) * (2 - normSq (P *ᵥ d)) * normSq ψ := by
  have := normSq_commutator_ketbra_le hP d ψ
  rw [eq_sub_of_add_eq' (normSq_projection_add hP d), hd, ← normSq_neg, neg_sub] at this
  simpa only [sub_mulVec, one_mulVec, mulVec_sub, sub_sub_sub_cancel_left] using this

end Reflection

/-! ## Compression -/

variable {Y : Type} [Fintype Y]

@[simp] theorem uniformCell_none : uniformCell Y none = 0 := rfl

@[simp] theorem uniformCell_some (y : Y) : uniformCell Y (some y) = uniformKet Y y := rfl

theorem braket_uniformCell (ψ : Ket (Option Y)) : braket (uniformCell Y) ψ = braket (uniformKet Y) fun y => ψ (some y) := by
  simp [braket_def, Fintype.sum_option]

theorem isState_uniformCell [Nonempty Y] : IsState (uniformCell Y) := by
  simpa [IsState, normSq, Fintype.sum_option] using isState_uniformKet (ι := Y)

variable [DecidableEq Y]

theorem compression_mulVec (ψ : Ket (Option Y)) :
    compression Y *ᵥ ψ = ψ - (ψ none - braket (uniformCell Y) ψ) • (ket none - uniformCell Y) := by
  rw [compression, sub_mulVec, one_mulVec, ketbra_mulVec, braket_sub_left, braket_ket_left]

@[simp] theorem conjTranspose_compression : (compression Y)ᴴ = compression Y := by
  rw [compression, conjTranspose_sub, conjTranspose_one, conjTranspose_ketbra]

/-- Writes a value into a cell and compresses the cell. -/
def compressValue (Y : Type) [Fintype Y] [DecidableEq Y] : Matrix (Option Y) Y ℂ := compression Y * basisMap some

/-- The component of `ξ` along the uniform superposition becomes |⊥⟩, and the rest stays. So the trivial character becomes |⊥⟩,
and every other character is stored as it is. -/
theorem compressValue_mulVec (ξ : Ket Y) : compressValue Y *ᵥ ξ =
    fun c => c.elim (braket (uniformKet Y) ξ) (ξ - braket (uniformKet Y) ξ • uniformKet Y) := by
  have atNone : (basisMap some *ᵥ ξ) none = 0 := by simp [mulVec, dotProduct, basisMap_apply]
  have atSome := basisMap_mulVec_image (Option.some_injective Y) ξ
  rw [compressValue, ← mulVec_mulVec, compression_mulVec, braket_uniformCell]
  ext (_ | y) <;> simp [atNone, atSome, ket_def]

variable [Nonempty Y]

theorem normSq_none_sub_uniformCell : normSq (ket none - uniformCell Y) = 2 := by
  rw [normSq_sub, isState_uniformCell.normSq_eq]; norm_num

@[simp] theorem compression_mul_self : compression Y * compression Y = 1 :=
  one_sub_ketbra_mul_self normSq_none_sub_uniformCell

theorem isUnitary_compression : IsUnitary (compression Y) := by simp [IsIsometry]

theorem isIsometry_compressValue : IsIsometry (compressValue Y) :=
  isUnitary_compression.mul (isIsometry_basisMap (Option.some_injective Y))

omit [Nonempty Y] in
theorem compression_mulVec_none : compression Y *ᵥ ket none = uniformCell Y := by rw [compression_mulVec]; simp

theorem compression_mulVec_uniformCell : compression Y *ᵥ uniformCell Y = ket none := by
  rw [← compression_mulVec_none, mulVec_mulVec, compression_mul_self, one_mulVec]

theorem compressValue_mulVec_uniformKet : compressValue Y *ᵥ uniformKet Y = ket none := by
  rw [compressValue_mulVec, isState_uniformKet.braket_self]
  ext (_ | y) <;> simp [ket_def]

end Shared.Quantum
