import Mathlib
/-!
# Graded modules (Section 4.1)

The ring Aₙ = K[t, u₁, …, uₙ]/(uᵢ² - t uᵢ) has a basis of monomials tᵃ u_S, and a product of two of them is again one of
them. A monomial is determined by its degree and its set S of variables, and in a product these sets are united.

So a graded Aₙ-module is a functor to vector spaces, from the category whose objects are the degrees and whose morphisms
are the monomials. In this form Mathlib knows that graded modules are an abelian category.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits Filter

variable {K : Type} [Field K] {n : ℕ} {j k l : ℤ} {S T : Fin n → Bool}

/-! ## Monomials -/

/-- The size of a set of variables, which is given by its indicator. -/
def weight (S : Fin n → Bool) : ℕ := ∑ i, (S i).toNat

@[simp] theorem weight_bot : weight (⊥ : Fin n → Bool) = 0 := by simp [weight]

@[simp] theorem weight_cons (b : Bool) : weight (Fin.cons b S) = b.toNat + weight S := Fin.sum_univ_succ _

theorem weight_eq_tail (S : Fin (n + 1) → Bool) : weight S = (S 0).toNat + weight (Fin.tail S) := Fin.sum_univ_succ _

theorem fits_sup (hS : j + weight S ≤ k) (hT : k + weight T ≤ l) : j + weight (S ⊔ T) ≤ l := by
  have : weight (S ⊔ T) ≤ weight S + weight T := (Finset.sum_le_sum fun i _ => by
    rw [Pi.sup_apply]; cases S i <;> cases T i <;> decide).trans_eq Finset.sum_add_distrib
  omega

/-- A monomial of degree k - j. It is the product of the variables in `vars` and a power of `t`. -/
@[ext] structure Monomial (n : ℕ) (j k : ℤ) where
  vars : Fin n → Bool
  fits : j + weight vars ≤ k

/-- An integer, as an object of the category of monomials. -/
structure Degree (n : ℕ) where
  val : ℤ

instance : SmallCategory (Degree n) where
  Hom j k := Monomial n j.val k.val
  id _ := ⟨⊥, by simp⟩
  comp a b := ⟨a.vars ⊔ b.vars, fits_sup a.fits b.fits⟩
  id_comp _ := Monomial.ext (bot_sup_eq _)
  comp_id _ := Monomial.ext (sup_bot_eq _)
  assoc _ _ _ := Monomial.ext (sup_assoc ..)

variable (K n) in
/-- A graded Aₙ-module `M`. Its part of degree `j` is `M.obj ⟨j⟩`. -/
abbrev GradedModule := Degree n ⥤ ModuleCat.{0} K

instance : HasDerivedCategory (GradedModule K n) := .standard _

namespace GradedModule
variable (M : GradedModule K n) {A B : GradedModule K n}

/-! ## Calculating with elements -/

/-- Multiplication by the monomial of degree k - j with the variables `S`. For `S = ⊥` this is a power of `t`. -/
def act (S : Fin n → Bool) (j k : ℤ) (fits : j + weight S ≤ k := by (try simp) <;> omega) :
    M.obj ⟨j⟩ →ₗ[K] M.obj ⟨k⟩ :=
  (M.map (X := ⟨j⟩) (Y := ⟨k⟩) ⟨S, fits⟩).hom

@[simp] theorem act_self (fits) (v : M.obj ⟨j⟩) : M.act ⊥ j j fits v = v := congr($(M.map_id ⟨j⟩).hom v)

@[simp] theorem act_act (hS hT) (v : M.obj ⟨j⟩) :
    M.act T k l hT (M.act S j k hS v) = M.act (S ⊔ T) j l (fits_sup hS hT) v :=
  congr($(M.map_comp (X := ⟨j⟩) (Y := ⟨k⟩) (Z := ⟨l⟩) ⟨S, hS⟩ ⟨T, hT⟩).hom v).symm

@[simp] theorem app_act (f : A ⟶ B) (fits) (v : A.obj ⟨j⟩) :
    f.app ⟨k⟩ (A.act S j k fits v) = B.act S j k fits (f.app ⟨j⟩ v) :=
  congr($(f.naturality (X := ⟨j⟩) (Y := ⟨k⟩) ⟨S, fits⟩).hom v)

theorem hom_ext {f g : A ⟶ B} (h : ∀ (j : ℤ) (v : A.obj ⟨j⟩), f.app ⟨j⟩ v = g.app ⟨j⟩ v) : f = g := by
  ext ⟨j⟩ v
  exact h j v

/-- The graded module with given parts and a given action of the monomials. -/
abbrev ofAction (V : ℤ → ModuleCat.{0} K) (act : ∀ (S : Fin n → Bool) (j k : ℤ), j + weight S ≤ k → V j →ₗ[K] V k)
    (one : ∀ j fits v, act ⊥ j j fits v = v)
    (mul : ∀ S T j k l hS hT v, act T k l hT (act S j k hS v) = act (S ⊔ T) j l (fits_sup hS hT) v) :
    GradedModule K n where
  obj j := V j.val
  map a := ModuleCat.ofHom (act a.vars _ _ a.fits)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext (one _ _))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => (mul ..).symm)

@[simp] theorem act_ofAction (V : ℤ → ModuleCat.{0} K) (act one mul fits) :
    (ofAction (n := n) V act one mul).act S j k fits = act S j k fits := rfl

/-- The homomorphism with given parts. -/
def homMk (f : ∀ j : ℤ, A.obj ⟨j⟩ →ₗ[K] B.obj ⟨j⟩)
    (commutes : ∀ S j k fits v, f k (A.act S j k fits v) = B.act S j k fits (f j v)) : A ⟶ B where
  app j := ModuleCat.ofHom (f j.val)
  naturality _ _ a := ModuleCat.hom_ext (LinearMap.ext (commutes a.vars _ _ a.fits))

@[simp] theorem homMk_app (f : ∀ j : ℤ, A.obj ⟨j⟩ →ₗ[K] B.obj ⟨j⟩) (commutes) :
    ((homMk f commutes).app ⟨j⟩).hom = f j := rfl

/-- The isomorphism with given parts. -/
def isoMk (e : ∀ j : ℤ, A.obj ⟨j⟩ ≃ₗ[K] B.obj ⟨j⟩)
    (commutes : ∀ S j k fits v, e k (A.act S j k fits v) = B.act S j k fits (e j v)) : A ≅ B :=
  NatIso.ofComponents (fun j => (e j.val).toModuleIso) fun a =>
    ModuleCat.hom_ext (LinearMap.ext (commutes a.vars _ _ a.fits))

/-! ## Exactness is tested in each degree -/

theorem isZero_iff : IsZero M ↔ ∀ j : ℤ, Subsingleton (M.obj ⟨j⟩) := by
  simp only [Functor.isZero_iff, ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h _ => h _, fun h j => h j.val⟩

theorem exact_iff (C : ShortComplex (GradedModule K n)) :
    C.Exact ↔ ∀ j : ℤ, Function.Exact (C.f.app ⟨j⟩) (C.g.app ⟨j⟩) := by
  have reflects : JointlyReflectIsomorphisms fun j : ℤ => (evaluation (Degree n) (ModuleCat.{0} K)).obj ⟨j⟩ :=
    ⟨fun f h => (NatTrans.isIso_iff_isIso_app f).2 fun j => h j.val⟩
  exact (reflects.exact_iff C).trans
    (forall_congr' fun _ => ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _)

theorem shortExact (C : ShortComplex (GradedModule K n)) (injective : ∀ j : ℤ, Function.Injective (C.f.app ⟨j⟩))
    (exact : ∀ j : ℤ, Function.Exact (C.f.app ⟨j⟩) (C.g.app ⟨j⟩))
    (surjective : ∀ j : ℤ, Function.Surjective (C.g.app ⟨j⟩)) : C.ShortExact where
  exact := (exact_iff C).2 exact
  mono_f := (NatTrans.mono_iff_mono_app _).2 fun j => (ModuleCat.mono_iff_injective _).2 (injective j.val)
  epi_g := (NatTrans.epi_iff_epi_app _).2 fun j => (ModuleCat.epi_iff_surjective _).2 (surjective j.val)

/-! ## Finitely generated modules -/

/-- The module is finitely generated. Since Aₙ is finite over K[t], this says that the parts have finite dimension,
that they vanish in low degrees, and that `t` is bijective in high degrees. -/
structure IsFinite : Prop where
  finiteDimensional : ∀ j : ℤ, FiniteDimensional K (M.obj ⟨j⟩)
  low : ∀ᶠ j : ℤ in atBot, Subsingleton (M.obj ⟨j⟩)
  high : ∀ᶠ j : ℤ in atTop, Function.Bijective (M.act ⊥ j (j + 1))

variable {M}

theorem IsFinite.bijective_powers (finite : M.IsFinite) :
    ∀ᶠ j : ℤ in atTop, ∀ k (_ : j ≤ k), Function.Bijective (M.act ⊥ j k) := by
  filter_upwards [eventually_forall_ge_atTop.2 finite.high] with j high k le
  induction k, le using Int.leInduction with
  | base => exact Function.Involutive.bijective fun _ => by simp
  | succ k le ih => simpa [Function.comp_def] using (high k le).comp ih

theorem IsFinite.of_isZero (zero : IsZero M) : M.IsFinite :=
  have := M.isZero_iff.1 zero
  ⟨inferInstance, .of_forall this, .of_forall fun _ => ⟨Function.injective_of_subsingleton _,
    Function.surjective_to_subsingleton _⟩⟩

theorem IsFinite.of_iso (finite : A.IsFinite) (e : A ≅ B) : B.IsFinite := by
  let part (j : ℤ) := (e.app ⟨j⟩).toLinearEquiv
  refine ⟨fun j => have := finite.finiteDimensional j; (part j).finiteDimensional,
    finite.low.mono fun j _ => (part j).symm.subsingleton, finite.high.mono fun j h => ?_⟩
  have square : B.act ⊥ j (j + 1) ∘ part j = part (j + 1) ∘ A.act ⊥ j (j + 1) :=
    funext fun v => (app_act e.hom _ v).symm
  rw [← Function.Bijective.of_comp_iff _ (part j).bijective, square]
  exact (part _).bijective.comp h

/-- The middle term of an exact sequence is finitely generated if the four others are. -/
theorem IsFinite.of_exact {A' B' : GradedModule K n} {e : A' ⟶ A} {f : A ⟶ M} {g : M ⟶ B} {h : B ⟶ B'} {ef fg gh}
    (left : (ShortComplex.mk e f ef).Exact) (middle : (ShortComplex.mk f g fg).Exact)
    (right : (ShortComplex.mk g h gh).Exact) (hA' : A'.IsFinite) (hA : A.IsFinite) (hB : B.IsFinite)
    (hB' : B'.IsFinite) : M.IsFinite := by
  rw [exact_iff] at left middle right
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have := hA.finiteDimensional j
    have := hB.finiteDimensional j
    have := isNoetherian_of_range_eq_ker (f.app ⟨j⟩).hom (g.app ⟨j⟩).hom (LinearMap.exact_iff.1 (middle j)).symm
    infer_instance
  · filter_upwards [hA.low, hB.low] with j _ _
    exact Function.Surjective.subsingleton (f := f.app ⟨j⟩) fun v =>
      (middle j v).1 (Subsingleton.elim (α := B.obj ⟨j⟩) ..)
  · filter_upwards [hA'.high, hA.high, hB.high, hB'.high] with j h₁ h₂ h₄ h₅
    have square {X Y : GradedModule K n} (φ : X ⟶ Y) :
        (φ.app ⟨j + 1⟩).hom ∘ₗ X.act ⊥ j (j + 1) = Y.act ⊥ j (j + 1) ∘ₗ (φ.app ⟨j⟩).hom := LinearMap.ext (app_act φ _)
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _
      (square e) (square f) (square g) (square h) (left j) (middle j) (right j) (left _) (middle _) (right _)
      h₁.2 h₂ h₄ h₅.1

end GradedModule
end FourierGrowth
