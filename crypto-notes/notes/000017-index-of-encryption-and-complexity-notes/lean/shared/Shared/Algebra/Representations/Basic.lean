import Shared.Algebra.Representations.Defs

/-! # Unitary representations: the rules of calculation -/

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace UnitaryRep

variable {G H l m n : Type*} [Group G] [Group H] [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

section Apply

variable (σ : UnitaryRep G m) (ρ : UnitaryRep G n) (g h : G)

@[simp] theorem coe_mk (f : G → Matrix n n ℂ) (h₁ h₂ h₃) : ⇑(mk f h₁ h₂ h₃) = f := rfl

theorem apply_inv : ρ g⁻¹ = (ρ g)ᴴ := ρ.map_inv' g

@[simp] theorem conjTranspose_mul_self : (ρ g)ᴴ * ρ g = 1 := by rw [← apply_inv, ← map_mul ρ, inv_mul_cancel, map_one]

@[simp] theorem mul_conjTranspose_self : ρ g * (ρ g)ᴴ = 1 := by rw [← apply_inv, ← map_mul ρ, mul_inv_cancel, map_one]

theorem mem_unitaryGroup : ρ g ∈ unitaryGroup n ℂ := ⟨ρ.conjTranspose_mul_self g, ρ.mul_conjTranspose_self g⟩

@[simp] theorem trivial_apply : trivial G g = 1 := rfl

theorem ofMulAction_apply [MulAction G n] (y x : n) : ofMulAction G n g y x = if y = g • x then 1 else 0 := rfl

@[simp] theorem ofMulAction_mulVec [MulAction G n] (v : n → ℂ) : ofMulAction G n g *ᵥ v = fun y => v (g⁻¹ • y) := by
  ext y
  simp [mulVec, dotProduct, ofMulAction_apply, ← inv_smul_eq_iff]

@[simp] theorem sign_apply (g : Equiv.Perm n) (a b : Unit) : sign n g a b = (Equiv.Perm.sign g : ℤ) := rfl

@[simp] theorem comp_apply (f : H →* G) (h : H) : ρ.comp f h = ρ (f h) := rfl

@[simp] theorem tensor_apply : σ.tensor ρ g = σ g ⊗ₖ ρ g := rfl

@[simp] theorem dual_apply (a b : n) : ρ.dual g a b = star (ρ g a b) := congrFun₂ (ρ.apply_inv g) b a

/-! ## Characters -/

@[simp] theorem character_one : ρ.character 1 = Fintype.card n := by simp [character]

theorem character_inv : ρ.character g⁻¹ = star (ρ.character g) := by
  rw [character, apply_inv, trace_conjTranspose, character]

theorem character_mul_comm : ρ.character (g * h) = ρ.character (h * g) := by
  rw [character, character, map_mul ρ, map_mul ρ, trace_mul_comm]

@[simp] theorem character_conj : ρ.character (h * g * h⁻¹) = ρ.character g := by
  rw [character_mul_comm, inv_mul_cancel_left]

@[simp] theorem character_trivial : (trivial G).character g = 1 := by simp [character]

@[simp] theorem character_sign (g : Equiv.Perm n) : (sign n).character g = (Equiv.Perm.sign g : ℤ) := by
  simp [character, trace]

@[simp] theorem character_comp (f : H →* G) (h : H) : (ρ.comp f).character h = ρ.character (f h) := rfl

@[simp] theorem character_tensor : (σ.tensor ρ).character g = σ.character g * ρ.character g := trace_kronecker _ _

@[simp] theorem character_dual : ρ.dual.character g = star (ρ.character g) := ρ.character_inv g

/-- The character of a permutation representation counts fixed points. -/
theorem character_ofMulAction [MulAction G n] : (ofMulAction G n).character g = #{x : n | g • x = x} := by
  simp only [character, trace, diag_apply, ofMulAction_apply, eq_comm (b := g • _), sum_boole]

theorem character_regular [Fintype G] [DecidableEq G] :
    (ofMulAction G G).character g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  by_cases h : g = 1 <;> simp [character_ofMulAction, h]

end Apply

/-! ## Intertwiners and equivalence -/

section Intertwiners

variable {τ : UnitaryRep G l} {σ : UnitaryRep G m} {ρ : UnitaryRep G n} {T : Matrix n m ℂ} {S : Matrix m l ℂ}

theorem mem_intertwiners : T ∈ intertwiners σ ρ ↔ ∀ g, ρ g * T = T * σ g := Iff.rfl

theorem one_mem_intertwiners : 1 ∈ intertwiners ρ ρ := fun g => by rw [mul_one, one_mul]

theorem mul_mem_intertwiners (hT : T ∈ intertwiners σ ρ) (hS : S ∈ intertwiners τ σ) : T * S ∈ intertwiners τ ρ :=
  fun g => by rw [← Matrix.mul_assoc, hT g, Matrix.mul_assoc, hS g, Matrix.mul_assoc]

theorem conjTranspose_mem_intertwiners (hT : T ∈ intertwiners σ ρ) : Tᴴ ∈ intertwiners ρ σ := fun g => by
  simpa [apply_inv] using congrArg conjTranspose (hT g⁻¹).symm

theorem isInvariant_ker (hT : T ∈ intertwiners σ ρ) : σ.IsInvariant (LinearMap.ker T.mulVecLin) :=
  fun g v (hv : T *ᵥ v = 0) => show T *ᵥ _ = 0 by rw [mulVec_mulVec, ← hT g, ← mulVec_mulVec, hv, mulVec_zero]

theorem IsInvariant.map {W : Submodule ℂ (m → ℂ)} (hW : σ.IsInvariant W) (hT : T ∈ intertwiners σ ρ) :
    ρ.IsInvariant (W.map T.mulVecLin) := by
  rintro g _ ⟨v, hv, rfl⟩
  exact ⟨_, hW g v hv, by simp [hT g]⟩

theorem Equivalent.refl (ρ : UnitaryRep G n) : ρ.Equivalent ρ := ⟨1, one_mem_intertwiners, by simp⟩

theorem Equivalent.symm (h : σ.Equivalent ρ) : ρ.Equivalent σ :=
  let ⟨U, hU, h⟩ := h
  ⟨Uᴴ, conjTranspose_mem_intertwiners hU, by simpa using h.symm⟩

theorem Equivalent.trans (h : τ.Equivalent σ) (h' : σ.Equivalent ρ) : τ.Equivalent ρ := by
  obtain ⟨U, hU, hU₁, hU₂⟩ := h
  obtain ⟨V, hV, hV₁, hV₂⟩ := h'
  refine ⟨V * U, mul_mem_intertwiners hV hU, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV₁, Matrix.one_mul, hU₁]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU₂, Matrix.one_mul, hV₂]

theorem Equivalent.character_eq (h : σ.Equivalent ρ) : σ.character = ρ.character := by
  obtain ⟨U, hU, h₁, h₂⟩ := h
  ext g
  rw [character, character, ← mul_one (ρ g), ← h₂, ← Matrix.mul_assoc, hU g, trace_mul_cycle, h₁, one_mul]

theorem Equivalent.card_eq (h : σ.Equivalent ρ) : Fintype.card m = Fintype.card n := by
  simpa using congrFun h.character_eq 1

theorem Equivalent.comp (h : σ.Equivalent ρ) (f : H →* G) : (σ.comp f).Equivalent (ρ.comp f) :=
  h.imp fun _ hU => ⟨fun x => hU.1 (f x), hU.2⟩

theorem IsIrreducible.comp (h : ρ.IsIrreducible) {f : H →* G} (hf : Function.Surjective f) : (ρ.comp f).IsIrreducible :=
  ⟨h.nonempty, fun W hW => h.eq_bot_or_eq_top W (hf.forall.2 hW)⟩

theorem IsIrreducible.card_pos (h : ρ.IsIrreducible) : 0 < Fintype.card n := Fintype.card_pos_iff.2 h.nonempty

/-- The vectors that the whole group fixes. -/
def invariants (ρ : UnitaryRep G n) : Submodule ℂ (n → ℂ) where
  carrier := {v | ∀ g, ρ g *ᵥ v = v}
  zero_mem' _ := mulVec_zero _
  add_mem' hv hw g := by rw [mulVec_add, hv g, hw g]
  smul_mem' c _ hv g := by rw [mulVec_smul, hv g]

theorem mem_invariants {v : n → ℂ} : v ∈ ρ.invariants ↔ ∀ g, ρ g *ᵥ v = v := Iff.rfl

/-- The intertwiners from `σ` to `ρ` are the fixed vectors of the tensor product of `ρ` with the dual of `σ`. -/
theorem mem_invariants_tensor_dual : (fun p => T p.1 p.2) ∈ (ρ.tensor σ.dual).invariants ↔ T ∈ intertwiners σ ρ := by
  refine forall_congr' fun g => ?_
  have h : ρ.tensor σ.dual g *ᵥ (fun p => T p.1 p.2) = fun p => (ρ g * (T * (σ g)ᴴ)) p.1 p.2 := by
    ext p
    simp [mulVec, dotProduct, mul_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_comm (T _ _)]
  rw [h]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h : ρ g * (T * (σ g)ᴴ) = T := Matrix.ext fun a b => congrFun h (a, b)
    simpa [Matrix.mul_assoc] using congrArg (· * σ g) h
  · rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, mul_conjTranspose_self, Matrix.mul_one]

end Intertwiners

/-! ## The Fourier transform and the average -/

variable [Fintype G] (σ : UnitaryRep G m) (ρ : UnitaryRep G n) (f f' : G → ℂ) (g : G)

theorem fourier_apply (a b : n) : ρ.fourier f a b = ∑ g, f g * ρ g a b := by simp [fourier, Matrix.sum_apply]

@[simp] theorem fourier_zero : ρ.fourier 0 = 0 := by simp [fourier]

theorem fourier_add : ρ.fourier (f + f') = ρ.fourier f + ρ.fourier f' := by simp [fourier, add_smul, sum_add_distrib]

theorem fourier_sub : ρ.fourier (f - f') = ρ.fourier f - ρ.fourier f' := by simp [fourier, sub_smul]

theorem fourier_smul (c : ℂ) : ρ.fourier (c • f) = c • ρ.fourier f := by simp [fourier, Finset.smul_sum, mul_smul]

theorem trace_fourier : (ρ.fourier f).trace = ∑ g, f g * ρ.character g := by simp [fourier, character]

theorem conjTranspose_fourier : (ρ.fourier f)ᴴ = ρ.fourier fun g => star (f g⁻¹) := by
  rw [fourier, conjTranspose_sum]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp [apply_inv]

theorem apply_mul_fourier : ρ g * ρ.fourier f = ρ.fourier fun x => f (g⁻¹ * x) := by
  rw [fourier, Matrix.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => by simp

theorem fourier_mul_apply : ρ.fourier f * ρ g = ρ.fourier fun x => f (x * g⁻¹) := by
  rw [fourier, Matrix.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x => by simp

/-- The Fourier transform turns convolution into the product of matrices. -/
theorem fourier_mul_fourier : ρ.fourier f * ρ.fourier f' = ρ.fourier fun x => ∑ g, f g * f' (g⁻¹ * x) := by
  rw [fourier, Matrix.sum_mul]
  simp only [Matrix.smul_mul, apply_mul_fourier]
  simp only [fourier, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact sum_comm

variable {σ ρ} in
theorem fourier_mul_of_mem_intertwiners {T : Matrix n m ℂ} (hT : T ∈ intertwiners σ ρ) :
    ρ.fourier f * T = T * σ.fourier f := by
  simp only [fourier, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hT _]

/-- Summing the translates of any matrix gives an intertwiner. -/
theorem sum_mem_intertwiners (M : Matrix n m ℂ) : ∑ g, ρ g * M * (σ g)ᴴ ∈ intertwiners σ ρ := fun h => by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by simp [Matrix.mul_assoc]

theorem average_eq_fourier : ρ.average = ρ.fourier fun _ => (Fintype.card G : ℂ)⁻¹ := Finset.smul_sum

@[simp] theorem apply_mul_average : ρ g * ρ.average = ρ.average := by rw [average_eq_fourier, apply_mul_fourier]

@[simp] theorem average_mul_apply : ρ.average * ρ g = ρ.average := by rw [average_eq_fourier, fourier_mul_apply]

theorem isHermitian_average : ρ.average.IsHermitian := by
  simp [IsHermitian, average_eq_fourier, conjTranspose_fourier]

theorem average_mulVec_mem (v : n → ℂ) : ρ.average *ᵥ v ∈ ρ.invariants := fun g => by
  rw [mulVec_mulVec, apply_mul_average]

theorem average_mulVec_eq_self_iff {v : n → ℂ} : ρ.average *ᵥ v = v ↔ v ∈ ρ.invariants := by
  refine ⟨fun h => h ▸ ρ.average_mulVec_mem v, fun h => ?_⟩
  rw [average, smul_mulVec, sum_mulVec, sum_congr rfl fun g _ => h g, sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

@[simp] theorem average_mul_self : ρ.average * ρ.average = ρ.average := ext_iff_mulVec.2 fun v => by
  rw [← mulVec_mulVec, ρ.average_mulVec_eq_self_iff.2 (ρ.average_mulVec_mem v)]

theorem trace_average : ρ.average.trace = (∑ g, ρ.character g) / Fintype.card G := by
  simp [average, character, div_eq_inv_mul]

end UnitaryRep
