import Mathlib

/-!
# Affine maps

A test on real inputs stays a test when an affine map is substituted into it (`RealTest.comp`, in `Tests`). The rules of
this file let `fun_prop` recognize a formula that is affine in its argument, by building Mathlib's `AffineMap` for it.
-/

namespace PlantedClique.Pca

open Finset Matrix

variable {U V W I J K : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The function `g` is an affine map, that is, a linear map plus a constant. -/
@[fun_prop] def Affine (g : U → V) : Prop := ∃ A : U →ᵃ[ℝ] V, A = g

namespace Affine

@[fun_prop] theorem id : Affine fun x : U => x := ⟨.id ℝ U, rfl⟩

@[fun_prop] theorem const (v : V) : Affine fun _ : U => v := ⟨.const ℝ U v, rfl⟩

@[fun_prop] theorem comp : ∀ {g : V → W} {f : U → V}, Affine g → Affine f → Affine fun x => g (f x)
  | _, _, ⟨g, rfl⟩, ⟨f, rfl⟩ => ⟨g.comp f, rfl⟩

/-- Most of the other rules apply a linear map to the result. -/
theorem linear {f : U → V} (h : Affine f) (L : V →ₗ[ℝ] W) : Affine fun x => L (f x) := comp ⟨L.toAffineMap, rfl⟩ h

section

variable {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]

@[fun_prop] theorem apply (i : I) : Affine fun x : ∀ i, X i => x i := ⟨.proj i, rfl⟩

@[fun_prop] theorem pi (f : U → ∀ i, X i) (h : ∀ i, Affine fun x => f x i) : Affine fun x i => f x i := by
  choose A same using h
  exact ⟨.pi A, funext₂ fun x i => congrFun (same i) x⟩

end

@[fun_prop] theorem fst {f : U → V × W} (h : Affine f) : Affine fun x => (f x).1 := h.linear (.fst ℝ V W)

@[fun_prop] theorem snd {f : U → V × W} (h : Affine f) : Affine fun x => (f x).2 := h.linear (.snd ℝ V W)

@[fun_prop] theorem prodMk : ∀ {f : U → V} {g : U → W}, Affine f → Affine g → Affine fun x => (f x, g x)
  | _, _, ⟨f, rfl⟩, ⟨g, rfl⟩ => ⟨f.prod g, rfl⟩

/-! ## Vectors and numbers -/

variable {f g : U → V} {a : U → ℝ}

@[fun_prop] theorem add (hf : Affine f) (hg : Affine g) : Affine fun x => f x + g x :=
  (hf.prodMk hg).linear (.fst ℝ V V + .snd ℝ V V)

@[fun_prop] theorem sub (hf : Affine f) (hg : Affine g) : Affine fun x => f x - g x :=
  (hf.prodMk hg).linear (.fst ℝ V V - .snd ℝ V V)

@[fun_prop] theorem const_smul (c : ℝ) (h : Affine f) : Affine fun x => c • f x := h.linear (.lsmul ℝ V c)

@[fun_prop] theorem sum (s : Finset I) {f : I → U → V} (h : ∀ i, Affine (f i)) : Affine fun x => ∑ i ∈ s, f i x := by
  simpa using (pi _ h).linear (∑ i ∈ s, .proj i)

@[fun_prop] theorem smul_const (v : V) (h : Affine a) : Affine fun x => a x • v := h.linear (.toSpanSingleton ℝ V v)

@[fun_prop] theorem const_mul (c : ℝ) (h : Affine a) : Affine fun x => c * a x := h.const_smul c

@[fun_prop] theorem mul_const (c : ℝ) (h : Affine a) : Affine fun x => a x * c := h.smul_const c

@[fun_prop] theorem div_const (c : ℝ) (h : Affine a) : Affine fun x => a x / c := h.mul_const c⁻¹

/-! ## Matrices -/

variable {u : U → I → ℝ} {A : U → Matrix I J ℝ}

@[fun_prop] theorem matrix_of {f : U → I → J → ℝ} (h : Affine f) : Affine fun x => Matrix.of (f x) := h

@[fun_prop] theorem vecMulVec_const (v : J → ℝ) (h : Affine u) : Affine fun x => vecMulVec (u x) v :=
  h.linear ((vecMulVecBilin ℝ ℝ).flip v)

@[fun_prop] theorem const_mulVec [Fintype I] (B : Matrix K I ℝ) (h : Affine u) : Affine fun x => B *ᵥ u x :=
  h.linear B.mulVecLin

@[fun_prop] theorem mulVec_const [Fintype J] (v : J → ℝ) (h : Affine A) : Affine fun x => A x *ᵥ v :=
  h.linear ((mulVecBilin ℝ ℝ).flip v)

@[fun_prop] theorem matrix_mul_const [Fintype J] (B : Matrix J K ℝ) (h : Affine A) : Affine fun x => A x * B :=
  h.linear (mulRightLinearMap I ℝ B)

/-- An affine function of a vector has the usual formula. -/
theorem exists_coefficients [Fintype J] {g : (J → ℝ) → ℝ} (h : Affine g) :
    ∃ a : J → ℝ, ∀ x, g x = ∑ j, a j * x j + g 0 := by
  classical
  obtain ⟨g, rfl⟩ := h
  obtain ⟨a, form⟩ := (dotProductEquiv ℝ J).surjective g.linear
  exact ⟨a, fun x => (congrFun g.decomp x).trans congr($form.symm x + g 0)⟩

end Affine

end PlantedClique.Pca
