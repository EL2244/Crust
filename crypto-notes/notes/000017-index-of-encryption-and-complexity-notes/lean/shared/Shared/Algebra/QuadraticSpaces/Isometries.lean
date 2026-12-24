import Shared.Algebra.QuadraticSpaces.Basic

/-! # The orthogonal group -/

noncomputable section
open Module Submodule

namespace QuadraticSpace

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [QuadraticSpace K V]
  [AddCommGroup W] [Module K W] [QuadraticSpace K W]

theorem injective_of_form {f : V →ₗ[K] W} (h : ∀ x y, form (f x) (f y) = form x y) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun x hx => nondegenerate x fun y => by simp [← h, hx]

variable (K V) in
/-- The group of linear bijections that preserve the form. -/
def Orthogonal : Type := (form : LinearMap.BilinForm K V).IsometryEquiv (form : LinearMap.BilinForm K V)

namespace Orthogonal
variable (g h : Orthogonal K V) (x y : V) {X Y : Submodule K V}

/-- The isometry as a linear bijection. -/
def equiv : V ≃ₗ[K] V := g.toLinearEquiv

theorem form_equiv : form (g.equiv x) (g.equiv y) = form x y := g.map_app y x

instance : FunLike (Orthogonal K V) V V :=
  ⟨fun g => g.equiv, fun ⟨_, _⟩ ⟨_, _⟩ h => by congr; exact DFunLike.coe_injective h⟩

instance : LinearMapClass (Orthogonal K V) K V V where
  map_add g := g.equiv.map_add
  map_smulₛₗ g := g.equiv.map_smul

@[ext] theorem ext {g h : Orthogonal K V} (eq : ∀ x, g x = h x) : g = h := DFunLike.ext g h eq

instance [Finite V] : Finite (Orthogonal K V) := .of_injective _ DFunLike.coe_injective

@[simp] theorem form_map : form (g x) (g y) = form x y := g.form_equiv x y

instance : Group (Orthogonal K V) where
  one := ⟨.refl K V, fun _ _ => rfl⟩
  mul g h := ⟨h.equiv.trans g.equiv, fun x y => (g.form_equiv _ _).trans (h.form_equiv x y)⟩
  inv g := ⟨g.equiv.symm, fun x y => by rw [← g.form_equiv]; simp⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel g := ext g.equiv.symm_apply_apply

instance : Inhabited (Orthogonal K V) := ⟨1⟩

@[simp] theorem coe_one : ⇑(1 : Orthogonal K V) = id := rfl
@[simp] theorem mul_apply : (g * h) x = g (h x) := rfl
theorem coe_mul : ⇑(g * h) = g ∘ h := rfl
@[simp] theorem inv_apply_self : g⁻¹ (g x) = x := g.equiv.symm_apply_apply x
@[simp] theorem apply_inv_self : g (g⁻¹ x) = x := g.equiv.apply_symm_apply x

theorem bijective : Function.Bijective g := g.equiv.bijective
theorem injective : Function.Injective g := g.equiv.injective

@[simp] theorem apply_eq_zero : g x = 0 ↔ x = 0 := g.injective.eq_iff' (map_zero g)

theorem form_apply_left : form (g x) y = form x (g⁻¹ y) := by rw [← g.form_map x, apply_inv_self]

/-- The isometry as a linear map. -/
def linear : V →ₗ[K] V := g.equiv

@[simp] theorem coe_linear : ⇑g.linear = g := rfl

/-- In finite dimension, a linear map that preserves the form is an isometry. -/
def of [FiniteDimensional K V] (f : V →ₗ[K] V) (h : ∀ x y, form (f x) (f y) = form x y) : Orthogonal K V :=
  ⟨.ofInjectiveEndo f (injective_of_form h), h⟩

@[simp] theorem coe_of [FiniteDimensional K V] (f : V →ₗ[K] V) (h) : ⇑(of f h) = f := rfl

/-- An isometry on each summand. -/
def prod (g : Orthogonal K V) (h : Orthogonal K W) : Orthogonal K (V × W) :=
  ⟨g.equiv.prodCongr h.equiv, fun x y => congrArg₂ (· + ·) (g.form_map x.1 y.1) (h.form_map x.2 y.2)⟩

@[simp] theorem prod_apply (h : Orthogonal K W) (x : V × W) : g.prod h x = (g x.1, h x.2) := rfl
@[simp] theorem prod_inv (h : Orthogonal K W) : (g.prod h)⁻¹ = g⁻¹.prod h⁻¹ := rfl
theorem prod_mul_prod (a b : Orthogonal K W) : g.prod a * h.prod b = (g * h).prod (a * b) := rfl

/-! ## The actions on vectors and on subspaces -/

instance : MulAction (Orthogonal K V) V where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_def : g • x = g x := rfl

instance : MulAction (Orthogonal K V) (Submodule K V) where
  smul g X := X.comap g⁻¹.linear
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem mem_smul {g : Orthogonal K V} {x : V} : x ∈ g • X ↔ g⁻¹ x ∈ X := .rfl

@[simp] theorem apply_mem_smul : g x ∈ g • X ↔ x ∈ X := by simp [mem_smul]

theorem smul_eq_iff {g : Orthogonal K V} : g • X = Y ↔ ∀ x, x ∈ X ↔ g x ∈ Y := by
  rw [SetLike.ext_iff, g.bijective.2.forall]
  simp

theorem smul_eq_map (X : Submodule K V) : g • X = X.map g.linear := smul_eq_iff.2 (by simp [g.injective.eq_iff])

@[simp] theorem finrank_smul (X : Submodule K V) : finrank K ↥(g • X) = finrank K X := by
  rw [smul_eq_map, finrank_map_of_injective (f := g.linear) g.injective]

theorem smul_inf (X Y : Submodule K V) : g • (X ⊓ Y) = g • X ⊓ g • Y := rfl

theorem smul_sup (X Y : Submodule K V) : g • (X ⊔ Y) = g • X ⊔ g • Y := by simp only [smul_eq_map, Submodule.map_sup]

@[simp] theorem smul_bot : g • (⊥ : Submodule K V) = ⊥ := smul_eq_iff.2 (by simp)

theorem smul_span_singleton : g • span K {x} = span K {g x} := by simp [smul_eq_map, Submodule.map_span]

theorem smul_ortho (X : Submodule K V) : g • X.ortho = (g • X).ortho := smul_eq_iff.2 fun x => by
  rw [mem_ortho (X := g • X), g.bijective.2.forall]
  simp [mem_ortho]

@[simp] theorem smul_le_smul : g • X ≤ g • Y ↔ X ≤ Y := ⟨fun h x => by simpa using @h (g x), fun h _ hx => h hx⟩

@[simp] theorem smul_le_ortho : g • X ≤ (g • X).ortho ↔ X ≤ X.ortho := by rw [← smul_ortho, smul_le_smul]

@[simp] theorem selfDual_smul : (g • X).SelfDual ↔ X.SelfDual := by
  rw [SelfDual, ← smul_ortho, (MulAction.injective g).eq_iff, SelfDual]

end Orthogonal
end QuadraticSpace
