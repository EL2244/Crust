import Shared.Quantum.Operators
import Shared.Quantum.Definitions.Circuits

/-! # An operator on some of the qubits -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
variable {ι κ μ : Type}

/-! ## Overwriting some of the bits -/

/-- The string `y`, with `v` written in the positions `w`. -/
def overwrite (w : κ ↪ ι) (v : κ → Bool) (y : ι → Bool) : ι → Bool := Function.extend w v y

section Overwrite
variable (w : κ ↪ ι) (v v' : κ → Bool) (x y : ι → Bool)

@[simp] theorem overwrite_apply (k : κ) : overwrite w v y (w k) = v k := w.injective.extend_apply v y k

theorem overwrite_of_notMem {i : ι} (h : i ∉ Set.range w) : overwrite w v y i = y i := Function.extend_apply' v y i h

@[simp] theorem overwrite_comp : overwrite w v y ∘ w = v := funext (overwrite_apply w v y)

theorem eq_overwrite_iff : x = overwrite w v y ↔ (∀ i, i ∉ Set.range w → x i = y i) ∧ x ∘ w = v := by
  refine ⟨fun h => h ▸ ⟨fun i => overwrite_of_notMem w v y, overwrite_comp w v y⟩, fun h => funext fun i => ?_⟩
  by_cases hi : i ∈ Set.range w
  · obtain ⟨k, rfl⟩ := hi
    rw [overwrite_apply]; exact congrFun h.2 k
  · rw [overwrite_of_notMem w v y hi, h.1 i hi]

@[simp] theorem overwrite_self : overwrite w (y ∘ w) y = y := ((eq_overwrite_iff ..).2 ⟨fun _ _ => rfl, rfl⟩).symm

@[simp] theorem overwrite_overwrite : overwrite w v (overwrite w v' y) = overwrite w v y :=
  (eq_overwrite_iff ..).2 ⟨fun i hi => by simp only [overwrite_of_notMem _ _ _ hi], overwrite_comp ..⟩

theorem overwrite_comp_of_disjoint {u : μ → ι} (h : ∀ k m, w k ≠ u m) : overwrite w v y ∘ u = y ∘ u :=
  funext fun m => overwrite_of_notMem w v y fun ⟨k, hk⟩ => h k m hk

theorem overwrite_comm (u : μ ↪ ι) (h : ∀ k m, w k ≠ u m) (t : μ → Bool) :
    overwrite w v (overwrite u t y) = overwrite u t (overwrite w v y) := by
  refine (eq_overwrite_iff ..).2 ⟨fun i hi => ?_, by rw [overwrite_comp_of_disjoint _ _ _ h, overwrite_comp]⟩
  by_cases hw : i ∈ Set.range w
  · obtain ⟨k, rfl⟩ := hw
    simp only [overwrite_apply]
  · simp only [overwrite_of_notMem _ _ _ hi, overwrite_of_notMem _ _ _ hw]

theorem overwrite_update [DecidableEq ι] [DecidableEq κ] (k : κ) (b : Bool) :
    overwrite w (update (y ∘ w) k b) y = update y (w k) b :=
  ((eq_overwrite_iff ..).2 ⟨fun i hi => update_of_ne (fun e => hi ⟨k, e.symm⟩) _ _,
    funext fun l => by simp [update_apply]⟩).symm

theorem overwrite_inl (z : ι ⊕ κ → Bool) : overwrite Embedding.inl x z = Sum.elim x (z ∘ Sum.inr) :=
  ((eq_overwrite_iff Embedding.inl x (Sum.elim x (z ∘ Sum.inr)) z).2
    ⟨by rintro (i | i) h; exacts [(h ⟨i, rfl⟩).elim, rfl], rfl⟩).symm

theorem overwrite_inr (z : ι ⊕ κ → Bool) : overwrite Embedding.inr v z = Sum.elim (z ∘ Sum.inl) v :=
  ((eq_overwrite_iff Embedding.inr v (Sum.elim (z ∘ Sum.inl) v) z).2
    ⟨by rintro (i | i) h; exacts [rfl, (h ⟨i, rfl⟩).elim], rfl⟩).symm

end Overwrite

/-! ## Entries -/

variable (w : κ ↪ ι) (U V : Op (κ → Bool))

theorem onWires_of_agree {y x : ι → Bool} (h : ∀ i, i ∉ Set.range w → y i = x i) : onWires w U y x = U (y ∘ w) (x ∘ w) :=
  ite_eq_left h

theorem onWires_of_not_agree {y x : ι → Bool} (h : ¬∀ i, i ∉ Set.range w → y i = x i) : onWires w U y x = 0 := ite_eq_right h

theorem onWires_add : onWires w (U + V) = onWires w U + onWires w V := by
  ext y x; simp only [onWires, of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem onWires_smul (c : ℂ) : onWires w (c • U) = c • onWires w U := by
  ext y x; simp only [onWires, of_apply, Matrix.smul_apply]; split_ifs <;> simp

theorem onWires_sub : onWires w (U - V) = onWires w U - onWires w V := by
  ext y x; simp only [onWires, of_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem conjTranspose_onWires : (onWires w U)ᴴ = onWires w Uᴴ := by
  ext y x
  rw [conjTranspose_apply]
  by_cases h : ∀ i, i ∉ Set.range w → y i = x i
  · rw [onWires_of_agree w Uᴴ h, onWires_of_agree w U fun i hi => (h i hi).symm, conjTranspose_apply]
  · rw [onWires_of_not_agree w Uᴴ h, onWires_of_not_agree w U fun h' => h fun i hi => (h' i hi).symm, star_zero]

theorem onWires_onWires (u : μ ↪ κ) (U : Op (μ → Bool)) : onWires w (onWires u U) = onWires (u.trans w) U := by
  ext y x
  by_cases h : ∀ i, i ∉ Set.range (u.trans w) → y i = x i
  · rw [onWires_of_agree _ U h, onWires_of_agree w _ fun i hi => h i fun ⟨m, hm⟩ => hi ⟨u m, hm⟩]
    exact onWires_of_agree u U fun k hk => h (w k) fun ⟨m, hm⟩ => hk ⟨m, w.injective hm⟩
  · rw [onWires_of_not_agree _ U h]
    by_cases hw : ∀ i, i ∉ Set.range w → y i = x i
    · rw [onWires_of_agree w _ hw]
      refine onWires_of_not_agree u U fun hu => h fun i hi => ?_
      by_cases hi' : i ∈ Set.range w
      · obtain ⟨k, rfl⟩ := hi'
        exact hu k fun ⟨m, hm⟩ => hi ⟨m, congrArg w hm⟩
      · exact hw i hi'
    · exact onWires_of_not_agree w _ hw

theorem onWires_equiv_apply (e : κ ≃ ι) (y x : ι → Bool) : onWires e.toEmbedding U y x = U (y ∘ e) (x ∘ e) :=
  onWires_of_agree _ U fun i hi => (hi (e.surjective i)).elim

@[simp] theorem onWires_refl : onWires (Embedding.refl κ) U = U :=
  Matrix.ext fun _ _ => onWires_of_agree _ U fun i hi => (hi ⟨i, rfl⟩).elim

section Finite
variable [Fintype ι] [Fintype κ]

theorem onWires_basisMap (f : (κ → Bool) → κ → Bool) :
    onWires w (basisMap f) = basisMap fun x => overwrite w (f (x ∘ w)) x := by
  ext y x
  by_cases h : ∀ i, i ∉ Set.range w → y i = x i
  · rw [onWires_of_agree w _ h]
    exact if_congr ((eq_overwrite_iff ..).trans (and_iff_right h)).symm rfl rfl
  · rw [onWires_of_not_agree w _ h, basisMap_apply, ite_eq_right fun e => h ((eq_overwrite_iff ..).1 e).1]

theorem onWires_diagonal (d : (κ → Bool) → ℂ) : onWires w (diagonal d) = diagonal fun x => d (x ∘ w) := by
  ext y x
  by_cases e : y = x
  · rw [e, onWires_of_agree w _ fun _ _ => rfl, diagonal_apply_eq, diagonal_apply_eq]
  · rw [diagonal_apply_ne _ e]
    by_cases h : ∀ i, i ∉ Set.range w → y i = x i
    · rw [onWires_of_agree w _ h]
      exact diagonal_apply_ne _ fun hw => e (((eq_overwrite_iff ..).2 ⟨h, hw⟩).trans (overwrite_self w x))
    · exact onWires_of_not_agree w _ h

@[simp] theorem onWires_one : onWires w (1 : Op (κ → Bool)) = 1 := onWires_diagonal w fun _ => 1

end Finite

/-! ## Action on vectors -/

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem onWires_mulVec (ψ : Ket (ι → Bool)) (y : ι → Bool) :
    (onWires w U *ᵥ ψ) y = (U *ᵥ fun v => ψ (overwrite w v y)) (y ∘ w) := by
  have entry (x : ι → Bool) : onWires w U y x = ∑ v, if x = overwrite w v y then U (y ∘ w) v else 0 := by
    by_cases h : ∀ i, i ∉ Set.range w → y i = x i
    · have iff (v : κ → Bool) : x = overwrite w v y ↔ x ∘ w = v :=
        (eq_overwrite_iff w v x y).trans (and_iff_right fun i hi => (h i hi).symm)
      simp [onWires_of_agree w U h, iff]
    · rw [onWires_of_not_agree w U h]
      exact (sum_eq_zero fun v _ => ite_eq_right fun e => h fun i hi => (((eq_overwrite_iff ..).1 e).1 i hi).symm).symm
  simp only [mulVec, dotProduct, entry, sum_mul]
  rw [sum_comm]; simp

theorem onWires_mul : onWires w (U * V) = onWires w U * onWires w V :=
  ext_ket fun x => funext fun y => by
    simp only [← mulVec_mulVec, onWires_mulVec, overwrite_overwrite, overwrite_comp]

theorem onWires_pow : ∀ n : ℕ, onWires w (U ^ n) = onWires w U ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, onWires_mul, onWires_pow n]

theorem IsIsometry.onWires {U : Op (κ → Bool)} (h : IsIsometry U) (w : κ ↪ ι) : IsUnitary (onWires w U) := by
  rw [IsUnitary, IsIsometry, conjTranspose_onWires, ← onWires_mul, h.conjTranspose_mul, onWires_one]

/-- On a product of a vector on the qubits `w` and a vector on the others, only the first factor changes. -/
theorem onWires_mulVec_mul (φ : Ket (κ → Bool)) {χ : Ket (ι → Bool)} (h : ∀ v y, χ (overwrite w v y) = χ y) :
    (onWires w U *ᵥ fun y => φ (y ∘ w) * χ y) = fun y => (U *ᵥ φ) (y ∘ w) * χ y := by
  ext y
  rw [onWires_mulVec]
  simp only [overwrite_comp, h, mulVec, dotProduct, sum_mul, mul_assoc]

/-- Operators on disjoint sets of qubits commute. -/
theorem onWires_comm [Fintype μ] [DecidableEq μ] (u : μ ↪ ι) (W : Op (μ → Bool)) (h : ∀ k m, w k ≠ u m) :
    onWires w U * onWires u W = onWires u W * onWires w U :=
  ext_ket fun x => funext fun y => by
    simp only [← mulVec_mulVec, onWires_mulVec, overwrite_comp_of_disjoint _ _ _ h,
      overwrite_comp_of_disjoint _ _ _ fun m k => (h k m).symm, overwrite_comm _ _ _ _ h]
    simp only [mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

/-! ## Two registers of qubits -/

theorem sum_sumElim {R : Type} [AddCommMonoid R] (f : (ι ⊕ κ → Bool) → R) : ∑ z, f z = ∑ x, ∑ v, f (Sum.elim x v) := by
  rw [← (Equiv.sumArrowEquivProdArrow ι κ Bool).symm.sum_comp, Fintype.sum_prod_type]; rfl

/-- The tensor product of a vector on the qubits `ι` and one on the qubits `κ`. -/
def sideBySide (φ : Ket (ι → Bool)) (χ : Ket (κ → Bool)) : Ket (ι ⊕ κ → Bool) := fun z => φ (z ∘ Sum.inl) * χ (z ∘ Sum.inr)

theorem normSq_sideBySide (φ : Ket (ι → Bool)) (χ : Ket (κ → Bool)) : normSq (sideBySide φ χ) = normSq φ * normSq χ := by
  simp [normSq, sum_sumElim, sideBySide, mul_pow, sum_mul_sum]

theorem IsState.sideBySide {φ : Ket (ι → Bool)} {χ : Ket (κ → Bool)} (hφ : IsState φ) (hχ : IsState χ) :
    IsState (sideBySide φ χ) := by rw [IsState, normSq_sideBySide, hφ.normSq_eq, hχ.normSq_eq, one_mul]

omit [DecidableEq ι] [DecidableEq κ] in
theorem sideBySide_ket (x : ι → Bool) (v : κ → Bool) : sideBySide (ket x) (ket v) = ket (Sum.elim x v) := by
  ext z
  have : z = Sum.elim x v ↔ z ∘ Sum.inl = x ∧ z ∘ Sum.inr = v := by simp [funext_iff]
  by_cases h : z ∘ Sum.inl = x <;> simp [sideBySide, ket_def, this, h]

theorem onWires_inl_sideBySide (A : Op (ι → Bool)) (φ : Ket (ι → Bool)) (χ : Ket (κ → Bool)) :
    onWires Embedding.inl A *ᵥ sideBySide φ χ = sideBySide (A *ᵥ φ) χ :=
  onWires_mulVec_mul Embedding.inl A φ (χ := fun z => χ (z ∘ Sum.inr)) fun v y => by rw [overwrite_inl]; rfl

theorem onWires_inr_sideBySide (φ : Ket (ι → Bool)) (χ : Ket (κ → Bool)) :
    onWires Embedding.inr U *ᵥ sideBySide φ χ = sideBySide φ (U *ᵥ χ) := by
  unfold sideBySide
  simp only [mul_comm (φ _)]
  exact onWires_mulVec_mul Embedding.inr U χ (χ := fun z => φ (z ∘ Sum.inl)) fun v y => by rw [overwrite_inr]; rfl

end Shared.Quantum
