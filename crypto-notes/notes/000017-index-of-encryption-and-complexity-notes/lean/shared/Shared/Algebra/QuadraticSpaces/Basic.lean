import Shared.LinearAlgebra.Subspaces

/-! # Quadratic spaces

A quadratic space is a vector space with a non-degenerate symmetric bilinear form. On `ι → K` the form is the dot
product, and a product of two spaces is their orthogonal sum. -/

noncomputable section
open Module

/-- A non-degenerate symmetric bilinear form. -/
class QuadraticSpace (K : outParam Type) (V : Type) [Field K] [AddCommGroup V] [Module K V] where
  form : LinearMap.BilinForm K V
  form_comm : ∀ x y, form x y = form y x
  nondegenerate : ∀ x, (∀ y, form x y = 0) → x = 0

open QuadraticSpace

variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V] [QuadraticSpace K V]
  [AddCommGroup W] [Module K W] [QuadraticSpace K W]

namespace QuadraticSpace

instance pi [Fintype ι] : QuadraticSpace K (ι → K) where
  form := dotProductBilin K K
  form_comm := dotProduct_comm
  nondegenerate x h := by
    classical
    funext i
    simpa [dotProductBilin_apply_apply] using h (Pi.single i 1)

instance prod : QuadraticSpace K (V × W) where
  form := LinearMap.mk₂ K (fun x y => form x.1 y.1 + form x.2 y.2) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  form_comm x y := congrArg₂ (· + ·) (form_comm x.1 y.1) (form_comm x.2 y.2)
  nondegenerate x h := Prod.ext (nondegenerate _ fun y => by simpa using h (y, 0))
    (nondegenerate _ fun y => by simpa using h (0, y))

theorem form_pi [Fintype ι] (x y : ι → K) : form x y = x ⬝ᵥ y := rfl

theorem form_prod (x y : V × W) : form x y = form x.1 y.1 + form x.2 y.2 := rfl

theorem form_injective : Function.Injective (form : V → V →ₗ[K] K) :=
  (injective_iff_map_eq_zero form).2 fun x h => nondegenerate x fun y => by rw [h]; rfl

theorem form_isRefl : (form : LinearMap.BilinForm K V).IsRefl := fun x y h => (form_comm y x).trans h

theorem form_nondegenerate : (form : LinearMap.BilinForm K V).Nondegenerate :=
  ⟨nondegenerate, fun y h => nondegenerate y fun x => (form_comm y x).trans (h x)⟩

/-- Every functional is the product with some vector. -/
theorem exists_form_eq [FiniteDimensional K V] (f : V →ₗ[K] K) : ∃ x, ∀ y, form x y = f y :=
  ⟨(form.toDual form_nondegenerate).symm f, LinearMap.BilinForm.apply_toDual_symm_apply f⟩

end QuadraticSpace

namespace Submodule
variable {X Y : Submodule K V} {x y : V}

/-- The orthogonal complement. -/
def ortho (X : Submodule K V) : Submodule K V := form.orthogonal X

/-- A subspace is self-orthogonal if `X ≤ X.ortho`, and self-dual if the two are equal. -/
def SelfDual (X : Submodule K V) : Prop := X.ortho = X

theorem mem_ortho : y ∈ X.ortho ↔ ∀ x ∈ X, form x y = 0 := .rfl

theorem mem_ortho' : y ∈ X.ortho ↔ ∀ x ∈ X, form y x = 0 := by simp only [mem_ortho, form_comm y]

theorem le_ortho_comm : X ≤ Y.ortho ↔ Y ≤ X.ortho :=
  ⟨fun h _ hy => mem_ortho'.2 fun _ hx => h hx _ hy, fun h _ hx => mem_ortho'.2 fun _ hy => h hy _ hx⟩

theorem ortho_anti (h : X ≤ Y) : Y.ortho ≤ X.ortho := fun _ hy x hx => hy x (h hx)

@[simp] theorem ortho_bot : (⊥ : Submodule K V).ortho = ⊤ := by ext; simp [mem_ortho]

@[simp] theorem ortho_top : (⊤ : Submodule K V).ortho = ⊥ :=
  eq_bot_iff.2 fun y hy => nondegenerate y fun x => mem_ortho'.1 hy x trivial

theorem ortho_sup (X Y : Submodule K V) : (X ⊔ Y).ortho = X.ortho ⊓ Y.ortho :=
  le_antisymm (le_inf (ortho_anti le_sup_left) (ortho_anti le_sup_right))
    (le_ortho_comm.1 (sup_le (le_ortho_comm.1 inf_le_left) (le_ortho_comm.1 inf_le_right)))

@[simp] theorem mem_ortho_span_singleton : y ∈ (span K {x}).ortho ↔ form x y = 0 :=
  ⟨fun h => h x (mem_span_singleton_self x), fun h z hz => by obtain ⟨c, rfl⟩ := mem_span_singleton.1 hz; simp [h]⟩

/-- An isotropic vector that is orthogonal to a self-orthogonal subspace can be added to it. -/
theorem sup_span_le_ortho (hX : X ≤ X.ortho) (hx : x ∈ X.ortho) (isotropic : form x x = 0) :
    X ⊔ span K {x} ≤ (X ⊔ span K {x}).ortho := by
  have h := (span_singleton_le_iff_mem x _).2 hx
  rw [ortho_sup]
  exact sup_le (le_inf hX (le_ortho_comm.1 h))
    (le_inf h ((span_singleton_le_iff_mem x _).2 (mem_ortho_span_singleton.2 isotropic)))

theorem SelfDual.le (h : X.SelfDual) : X ≤ X.ortho := Eq.ge h

theorem SelfDual.form_eq_zero (h : X.SelfDual) (hx : x ∈ X) (hy : y ∈ X) : form x y = 0 := h.le hy x hx

theorem SelfDual.mem_iff (h : X.SelfDual) : y ∈ X ↔ ∀ x ∈ X, form x y = 0 := (SetLike.ext_iff.1 h y).symm

theorem SelfDual.prod {Z : Submodule K W} (hX : X.SelfDual) (hZ : Z.SelfDual) : (X.prod Z).SelfDual := by
  refine Submodule.ext fun y => ⟨fun hy => ?_, fun hy x hx => ?_⟩
  · exact mem_prod.2 ⟨hX.mem_iff.2 fun x hx => by simpa [form_prod] using hy (x, 0) ⟨hx, Z.zero_mem⟩,
      hZ.mem_iff.2 fun z hz => by simpa [form_prod] using hy (0, z) ⟨X.zero_mem, hz⟩⟩
  · rw [form_prod, hX.form_eq_zero hx.1 hy.1, hZ.form_eq_zero hx.2 hy.2, add_zero]

variable [FiniteDimensional K V]

theorem exists_mem_ortho_form_eq_one (h : x ∉ X) : ∃ y ∈ X.ortho, form x y = 1 := by
  obtain ⟨f, one, zero⟩ := exists_dual_eq_one_of_notMem h
  obtain ⟨y, hy⟩ := exists_form_eq f
  exact ⟨y, mem_ortho'.2 fun z hz => (hy z).trans (zero z hz), by rw [form_comm, hy, one]⟩

@[simp] theorem ortho_ortho (X : Submodule K V) : X.ortho.ortho = X :=
  LinearMap.BilinForm.orthogonal_orthogonal form_nondegenerate form_isRefl X

theorem ortho_inf (X Y : Submodule K V) : (X ⊓ Y).ortho = X.ortho ⊔ Y.ortho := by
  rw [← ortho_ortho (X.ortho ⊔ Y.ortho), ortho_sup, ortho_ortho, ortho_ortho]

theorem finrank_add_finrank_ortho (X : Submodule K V) : finrank K X + finrank K X.ortho = finrank K V := by
  rw [ortho, LinearMap.BilinForm.finrank_orthogonal form_nondegenerate, Nat.add_sub_cancel' X.finrank_le]

theorem SelfDual.finrank_eq (h : X.SelfDual) : 2 * finrank K X = finrank K V := by
  have := X.finrank_add_finrank_ortho
  rw [h] at this
  omega

theorem selfDual_of_finrank (h : X ≤ X.ortho) (half : 2 * finrank K X = finrank K V) : X.SelfDual :=
  (eq_of_le_of_finrank_eq h (by have := X.finrank_add_finrank_ortho; omega)).symm

/-- How a self-dual subspace meets a subspace and its orthogonal complement. -/
theorem SelfDual.finrank_inf (h : X.SelfDual) (Y : Submodule K V) :
    finrank K ↥(X ⊓ Y) + finrank K X = finrank K Y + finrank K ↥(X ⊓ Y.ortho) := by
  have sum := (X ⊔ Y).finrank_add_finrank_ortho
  rw [ortho_sup, h] at sum
  have := finrank_sup_add_finrank_inf_eq X Y
  have := h.finrank_eq
  omega

end Submodule
