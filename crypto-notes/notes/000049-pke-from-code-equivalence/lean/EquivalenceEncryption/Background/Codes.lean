import EquivalenceEncryption.Definitions.Problem
import Shared.Algebra.Codes.Dual
import Shared.Probability.Basic

/-! # Elementary facts about codes and their images -/

noncomputable section
namespace EquivalenceEncryption
open Matrix
variable {p : OddPrime} {n B : ℕ} {C D : Code p n} {X Y : Table p n} {u v : Fin n → 𝔽 p}

theorem OddPrime.two_lt (p : OddPrime) : 2 < p.val := lt_of_le_of_ne p.prime.two_le p.odd.symm

instance : NeZero (2 : 𝔽 p) := ⟨Ring.two_ne_zero ((ZMod.ringChar_zmod_n _).trans_ne p.odd)⟩

/-! ## Images -/

theorem mem_imageCode : v ∈ C ⬝ X ↔ ∃ u ∈ C, u ᵥ* X = v := Submodule.mem_map

theorem imageCode_le_iff : C ⬝ X ≤ D ↔ ∀ u ∈ C, u ᵥ* X ∈ D := Submodule.map_le_iff_le_comap

theorem imageCode_mono (h : C ≤ D) (X : Table p n) : C ⬝ X ≤ D ⬝ X := Submodule.map_mono h

theorem imageCode_mul (C : Code p n) (X Y : Table p n) : C ⬝ (X * Y) = C ⬝ X ⬝ Y := by
  ext v
  simp [mem_imageCode]

@[simp] theorem imageCode_one (C : Code p n) : C ⬝ 1 = C := by
  ext v
  simp [mem_imageCode]

theorem imageCode_smul_le (C : Code p n) (a : 𝔽 p) (X : Table p n) : C ⬝ (a • X) ≤ C ⬝ X :=
  imageCode_le_iff.2 fun u hu => mem_imageCode.2 ⟨a • u, C.smul_mem a hu, by rw [smul_vecMul, vecMul_smul]⟩

theorem imageCode_smul (C : Code p n) {a : 𝔽 p} (ha : a ≠ 0) (X : Table p n) : C ⬝ (a • X) = C ⬝ X :=
  le_antisymm (imageCode_smul_le ..) (by simpa only [inv_smul_smul₀ ha] using imageCode_smul_le C a⁻¹ (a • X))

/-! ## Self-dual codes -/

theorem selfDual_iff : SelfDual C ↔ ∀ v, v ∈ C ↔ ∀ u ∈ C, u ⬝ᵥ v = 0 := eq_comm.trans SetLike.ext_iff

theorem SelfDual.mem_iff (h : SelfDual C) : v ∈ C ↔ ∀ u ∈ C, u ⬝ᵥ v = 0 := selfDual_iff.1 h v

theorem SelfDual.dotProduct_eq_zero (h : SelfDual C) (hu : u ∈ C) (hv : v ∈ C) : u ⬝ᵥ v = 0 := h.mem_iff.1 hv u hu

theorem SelfDual.two_mul_dim (h : SelfDual C) : 2 * LinearCode.dim C = n := by
  have sum := LinearCode.dim_add_dim_dual C
  rw [show LinearCode.dual C = C from h, Fintype.card_fin] at sum
  omega

/-- The dual of `C X` is the image of the dual under the inverse transpose of `X`. -/
theorem dual_imageCode (C : Code p n) (h : X * Yᵀ = 1) : LinearCode.dual (C ⬝ X) = LinearCode.dual C ⬝ Y := by
  have adjoint (u v : Fin n → 𝔽 p) : u ᵥ* X ⬝ᵥ v = u ⬝ᵥ v ᵥ* Xᵀ := by rw [vecMul_transpose, dotProduct_mulVec]
  have right : Y * Xᵀ = 1 := by simpa using congrArg transpose h
  refine le_antisymm (fun v hv => mem_imageCode.2 ⟨v ᵥ* Xᵀ, ?_, ?_⟩) (imageCode_le_iff.2 fun v hv w hw => ?_)
  · exact fun u hu => (adjoint u v).symm.trans (hv _ (mem_imageCode.2 ⟨u, hu, rfl⟩))
  · rw [vecMul_vecMul, mul_eq_one_comm.1 right, vecMul_one]
  · obtain ⟨u, hu, rfl⟩ := mem_imageCode.1 hw
    rw [adjoint, vecMul_vecMul, right, vecMul_one]
    exact hv u hu

/-- An orthogonal matrix takes self-dual codes to self-dual codes. -/
theorem SelfDual.image (h : SelfDual C) (orthogonal : X * Xᵀ = 1) : SelfDual (C ⬝ X) :=
  (dual_imageCode C orthogonal).trans (congrArg (· ⬝ X) h)

theorem Rigid.mono {B' : ℕ} (h : Rigid B C) (le : B' ≤ B) : Rigid B' C :=
  fun X small => h X fun i j => (small i j).trans (by exact_mod_cast le)

end EquivalenceEncryption
