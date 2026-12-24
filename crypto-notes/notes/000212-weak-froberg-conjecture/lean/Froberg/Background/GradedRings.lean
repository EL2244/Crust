import Froberg.Background.Cokernels
/-!
# Graded rings and matrices of forms

What the rings S and Rₙ have in common. Matrices of forms are graded maps on the free module, and the series
of the statements are the series of their cokernels in the sense of `Cokernels.lean`.
-/
noncomputable section
namespace Froberg
open Module Submodule Matrix
open PowerSeries (coeff coeff_mk)

variable {F R α ι : Type*} [Field F] [CommRing R] [Algebra F R]

/-- A grading of the algebra `R` in which each component has finite dimension, and only the constants have degree
zero. -/
class ConnectedGrading (forms : ℕ → Submodule F R) extends GradedRing forms where
  finite : ∀ e, FiniteDimensional F (forms e)
  zero : forms 0 = 1

attribute [instance] ConnectedGrading.finite

variable {forms : ℕ → Submodule F R}

theorem ConnectedGrading.finrank_zero [ConnectedGrading forms] [Nontrivial R] : finrank F (forms 0) = 1 := by
  rw [ConnectedGrading.zero (forms := forms), one_eq_span, finrank_span_singleton one_ne_zero]

/-- The quotient by a homogeneous ideal is the direct sum of the images of the components. -/
theorem isInternal_map [GradedAlgebra forms] {R' : Type*} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (onto : Function.Surjective φ) (homogeneous : (RingHom.ker φ).IsHomogeneous forms) :
    DirectSum.IsInternal fun e => (forms e).map φ.toLinearMap := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun e => ?_) ?_
  · simp only [← Submodule.map_iSup, Submodule.disjoint_def]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, same⟩
    have others : ⨆ (c) (_ : c ≠ e), forms c ≤ LinearMap.ker (GradedAlgebra.proj forms e) :=
      iSup₂_le fun c ne _ h => DirectSum.decompose_of_mem_ne forms h ne
    have : GradedAlgebra.proj forms e (a - b) ∈ RingHom.ker φ :=
      homogeneous e ((RingHom.sub_mem_ker_iff φ).2 same.symm)
    rwa [map_sub, LinearMap.mem_ker.1 (others hb), sub_zero, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same forms ha] at this
  · rw [← Submodule.map_iSup, (DirectSum.Decomposition.isInternal forms).submodule_iSup_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.2 onto

/-- So the quotient inherits the grading. -/
abbrev ConnectedGrading.map [ConnectedGrading forms] {R' : Type*} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (onto : Function.Surjective φ) (homogeneous : (RingHom.ker φ).IsHomogeneous forms) :
    ConnectedGrading fun e => (forms e).map φ.toLinearMap where
  one_mem := ⟨1, SetLike.one_mem_graded forms, map_one φ⟩
  mul_mem := by
    rintro c d _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.mul_mem_graded (A := forms) ha hb, map_mul φ a b⟩
  __ := (isInternal_map φ onto homogeneous).chooseDecomposition
  finite _ := inferInstance
  zero := by rw [ConnectedGrading.zero (forms := forms), Submodule.map_one]

/-! ## Matrices of forms -/

/-- The entries of `A` are forms of degree `d`. -/
def HasDegree (forms : ℕ → Submodule F R) (A : Matrix ι ι R) (d : ℕ) : Prop := ∀ a b, A a b ∈ forms d

theorem hasDegree_scalar [DecidableEq ι] {f : R} {d : ℕ} (hf : f ∈ forms d) :
    HasDegree forms (f • 1 : Matrix ι ι R) d := fun a b => by
  by_cases h : a = b <;> simp [h, hf]

variable [Fintype ι]

variable (F) in
/-- A matrix, as a linear map on column vectors. -/
def act (A : Matrix ι ι R) : End F (ι → R) := A.mulVecLin.restrictScalars F

@[simp] theorem act_apply (A : Matrix ι ι R) (v : ι → R) : act F A v = A *ᵥ v := rfl

theorem act_mul (A B : Matrix ι ι R) : act F (A * B) = act F A * act F B :=
  LinearMap.ext fun v => (mulVec_mulVec v A B).symm

@[simp] theorem act_zero : act F (0 : Matrix ι ι R) = 0 := LinearMap.ext zero_mulVec

theorem commute_act {A B : Matrix ι ι R} (h : Commute A B) : Commute (act F A) (act F B) := by
  rw [Commute, SemiconjBy, ← act_mul, ← act_mul, h.eq]

theorem commute_scalar [DecidableEq ι] (A : Matrix ι ι R) (f : R) : Commute A (f • 1) :=
  (Commute.one_right A).smul_right f

/-- The free module Rʳ with a basis in degree zero, as a graded space. -/
abbrev free (forms : ℕ → Submodule F R) (ι : Type*) (e : ℕ) : Submodule F (ι → R) := vectors ι (forms e)

/-- Variables that generate the ring generate every free module. -/
theorem Generates.free {σ : Type*} {x : σ → R} (hx : Generates forms fun j => LinearMap.mulLeft F (x j)) (ι : Type*)
    [Fintype ι] [DecidableEq ι] : Generates (free forms ι) fun j => act F (x j • 1) where
  raises j e v hv := mem_vectors.2 fun k => by simpa [smul_mulVec] using hx.raises j e _ (mem_vectors.1 hv k)
  spans e E h := vectors_le fun k => hx.spans e (E.comap (.single F (fun _ => R) k)) fun j a ha => by
    have := h j _ (single_mem_vectors k ha)
    rwa [act_apply, smul_mulVec, one_mulVec, ← Pi.single_smul] at this

theorem normalizedSeries_nonneg (A : α → Matrix ι ι R) : 0 ≼ normalizedSeries forms A :=
  nonneg_iff.2 fun e => by rw [normalizedSeries, coeff_mk]; positivity

variable [ConnectedGrading forms]

theorem HasDegree.mul {A B : Matrix ι ι R} {c d : ℕ} (hA : HasDegree forms A c) (hB : HasDegree forms B d) :
    HasDegree forms (A * B) (c + d) := fun a b => sum_mem fun k _ => SetLike.mul_mem_graded (hA a k) (hB k b)

theorem HasDegree.pow [DecidableEq ι] {A : Matrix ι ι R} (hA : HasDegree forms A 1) :
    ∀ k, HasDegree forms (A ^ k) k
  | 0 => by simpa using hasDegree_scalar (ι := ι) (SetLike.one_mem_graded forms)
  | k + 1 => pow_succ A k ▸ (hA.pow k).mul hA

theorem HasDegree.raises {A : Matrix ι ι R} {d : ℕ} (hA : HasDegree forms A d) :
    Raises (free forms ι) (act F A) d := fun e _ hv =>
  mem_vectors.2 fun a => sum_mem fun b _ => add_comm d e ▸ SetLike.mul_mem_graded (hA a b) (mem_vectors.1 hv b)

/-- A homogeneous vector in ∑ᵢ Aᵢ Rʳ is a sum of images of homogeneous vectors of the right degrees. -/
theorem mem_images_of_mem_span {A : α → Matrix ι ι R} {d : α → ℕ} (hA : ∀ i, HasDegree forms (A i) (d i))
    {e : ℕ} {w : ι → R} (he : w ∈ free forms ι e) (hw : w ∈ span F {w | ∃ i v, A i *ᵥ v = w}) :
    w ∈ images (free forms ι) (fun i => act F (A i)) d e := by
  let component (c : ℕ) : End F (ι → R) := (GradedAlgebra.proj forms c).compLeft ι
  rw [← show component e w = w from funext fun k => DirectSum.decompose_of_mem_same forms (mem_vectors.1 he k)]
  refine mem_comap.1 (span_le.2 ?_ hw)
  rintro _ ⟨i, v, rfl⟩
  have shift : component e (A i *ᵥ v) = if d i ≤ e then A i *ᵥ component (e - d i) v else 0 := by
    ext a
    have entry (b : ι) := DirectSum.coe_decompose_mul_of_left_mem forms (b := v b) e (hA i a b)
    split_ifs at entry ⊢ <;> simp [component, mulVec, dotProduct, entry, -DirectSum.decompose_mul]
  rw [SetLike.mem_coe, mem_comap, shift]
  split_ifs with h
  · exact mem_images (A := fun i => act F (A i)) i (mem_vectors.2 fun k => SetLike.coe_mem _) (Nat.sub_add_cancel h)
  · exact zero_mem _

/-- The normalized series of the statements can be computed degree by degree. -/
theorem coeff_normalizedSeries {A : α → Matrix ι ι R} {d : α → ℕ} (hA : ∀ i, HasDegree forms (A i) (d i))
    (e : ℕ) : coeff e (normalizedSeries forms A) =
      cokerDim (free forms ι) (fun i => act F (A i)) d e / Fintype.card ι := by
  rw [normalizedSeries, coeff_mk]
  congr 2
  exact le_antisymm
    (dimModulo_anti (V := free forms ι e) fun _ _ h =>
      images_le (E := span F {w | ∃ i v, A i *ᵥ v = w}) (A := fun i => act F (A i))
        (fun i _ _ v _ => subset_span ⟨i, v, rfl⟩) h)
    (dimModulo_anti (V := free forms ι e) fun _ => mem_images_of_mem_span hA)

theorem card_smul_normalizedSeries [Nonempty ι] {A : α → Matrix ι ι R} {d : α → ℕ}
    (hA : ∀ i, HasDegree forms (A i) (d i)) :
    (Fintype.card ι : ℝ) • normalizedSeries forms A = cokerSeries (free forms ι) (fun i => act F (A i)) d := by
  ext e
  rw [PowerSeries.coeff_smul, coeff_normalizedSeries hA, coeff_cokerSeries, smul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- A normalized series begins with 1. -/
theorem coeff_zero_normalizedSeries [Nontrivial R] [Nonempty ι] {A : α → Matrix ι ι R} {d : α → ℕ}
    (hA : ∀ i, HasDegree forms (A i) (d i)) (hd : ∀ i, 1 ≤ d i) : coeff 0 (normalizedSeries forms A) = 1 := by
  rw [coeff_normalizedSeries hA, cokerDim_zero hd, finrank_vectors, ConnectedGrading.finrank_zero, mul_one,
    div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- Forms are matrices of size one. -/
theorem normalizedSeries_size_one (f : α → R) :
    normalizedSeries forms (fun i => (f i • 1 : Matrix (Fin 1) (Fin 1) R)) = hilbertSeries forms f := by
  ext e
  rw [normalizedSeries, hilbertSeries, coeff_mk, coeff_mk, Fintype.card_fin, Nat.cast_one, div_one]
  set N := span F {w | ∃ i v, (f i • 1 : Matrix (Fin 1) (Fin 1) R) *ᵥ v = w}
  set I := Ideal.span (Set.range f)
  have down : N ≤ (I.restrictScalars F).comap (LinearMap.proj 0) := span_le.2 fun _ ⟨i, v, h⟩ => by
    rw [← h, smul_mulVec, one_mulVec]
    exact I.mul_mem_right _ (Ideal.subset_span ⟨i, rfl⟩)
  have up : ∀ a ∈ I, ∀ b, (fun _ => b * a) ∈ N := fun a ha => by
    induction ha using span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact fun b => subset_span ⟨i, fun _ => b, by rw [smul_mulVec, one_mulVec, mul_comm]; rfl⟩
    | zero => exact fun b => by rw [mul_zero]; exact zero_mem N
    | add _ _ _ _ h h' => exact fun b => by rw [mul_add]; exact add_mem (h b) (h' b)
    | smul c _ _ h => exact fun b => by rw [smul_eq_mul, ← mul_assoc]; exact h _
  congr 1
  exact le_antisymm
    (dimModulo_le_of_map (LinearMap.pi fun _ : Fin 1 => (LinearMap.id : R →ₗ[F] R))
      (fun a _ ha => by have := up a ha 1; rwa [one_mul] at this) fun _ _ h v hv => by
        rw [show v = fun _ => v 0 from funext fun k => congrArg v (Subsingleton.elim k 0)]
        exact h (v 0) (hv 0 trivial))
    (dimModulo_le_of_map (V := free forms (Fin 1) e) (LinearMap.proj 0 : (Fin 1 → R) →ₗ[F] R)
      (fun _ _ hv => down hv) fun _ _ h a ha => h (fun _ => a) fun _ _ => ha)

/-! ## Commuting tuples -/

namespace CommutingTuple
variable {d : α → ℕ} (A : CommutingTuple forms d)

instance : Nonempty (Fin A.size) := ⟨⟨0, A.size_pos⟩⟩

theorem raises (i : α) : Raises (free forms (Fin A.size)) (act F (A.matrix i)) (d i) := HasDegree.raises (A.degree i)

theorem series_nonneg : 0 ≼ A.series := normalizedSeries_nonneg _

theorem coeff_zero_series [Nontrivial R] (hd : ∀ i, 1 ≤ d i) : coeff 0 A.series = 1 :=
  coeff_zero_normalizedSeries A.degree hd

theorem size_smul_series :
    (A.size : ℝ) • A.series = cokerSeries (free forms (Fin A.size)) (fun i => act F (A.matrix i)) d := by
  rw [← card_smul_normalizedSeries A.degree, Fintype.card_fin, series]

/-- A sequence of forms is a commuting tuple of size one. -/
def ofForms (f : α → R) (hf : ∀ i, f i ∈ forms (d i)) : CommutingTuple forms d where
  size := 1
  size_pos := one_pos
  matrix i := f i • 1
  degree i := hasDegree_scalar (hf i)
  commute _ _ := commute_scalar _ _

theorem series_ofForms (f : α → R) (hf : ∀ i, f i ∈ forms (d i)) : (ofForms f hf).series = hilbertSeries forms f :=
  normalizedSeries_size_one f

end CommutingTuple

end Froberg
