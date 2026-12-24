import Froberg.Background.ModSquares
/-!
# Freeness (Lemma 5.2)

A graded module that is generated in degree zero and has the dimensions of a free module is free. Its graded
endomorphisms are therefore matrices of forms. This is how every construction on modules becomes a
construction on tuples of matrices.
-/
noncomputable section
namespace Froberg
open Module Submodule Matrix

variable {F R M σ : Type*} [Field F] [CommRing R] [Algebra F R] [AddCommGroup M] [Module F M]

/-- The map `θ` identifies the free module Rʳ with the graded space `G`, on which R acts through `ρ`. -/
structure IsCoordinates (forms : ℕ → Submodule F R) (G : ℕ → Submodule F M) (ρ : R →ₐ[F] End F M) {r : ℕ}
    (θ : (Fin r → R) →ₗ[F] M) : Prop where
  map_smul : ∀ (a : R) v, θ (a • v) = ρ a (θ v)
  onto : ∀ e, (free forms (Fin r) e).map θ = G e
  injective : ∀ e, ∀ v ∈ free forms (Fin r) e, θ v = 0 → v = 0

variable {forms : ℕ → Submodule F R} [ConnectedGrading forms] {G : ℕ → Submodule F M} {ρ : R →ₐ[F] End F M} {r : ℕ}

/-- **Lemma 5.2.** The multiplication map R ⊗ G₀ → G is surjective, and the two sides have the same dimensions. -/
theorem exists_coordinates [∀ e, FiniteDimensional F (G e)] {x : σ → R}
    (hx : Generates forms fun j => LinearMap.mulLeft F (x j)) (generated : Generates G fun j => ρ (x j))
    (rank : finrank F (G 0) = r) (dim : ∀ e, finrank F (G e) = r * finrank F (forms e)) :
    ∃ θ : (Fin r → R) →ₗ[F] M, IsCoordinates forms G ρ θ := by
  subst rank
  let b := finBasis F (G 0)
  let θ : (Fin (finrank F (G 0)) → R) →ₗ[F] M :=
    { toFun v := ∑ k, ρ (v k) (b k)
      map_add' v w := by simp [Finset.sum_add_distrib]
      map_smul' c v := by simp [Finset.smul_sum] }
  have hθ (v) : θ v = ∑ k, ρ (v k) (b k) := rfl
  have smul (a : R) (v) : θ (a • v) = ρ a (θ v) := by simp [hθ]
  have graded (k) (e : ℕ) : forms e ≤ (G e).comap (LinearMap.applyₗ (b k : M) ∘ₗ ρ.toLinearMap) := by
    induction e with
    | zero => simp [ConnectedGrading.zero, Submodule.one_le]
    | succ e ih => exact hx.spans e _ fun j a ha => by simpa using generated.raises j e _ (ih ha)
  have onto (e : ℕ) : G e ≤ (free forms _ e).map θ := by
    induction e with
    | zero =>
      refine fun w hw =>
        ⟨fun k => b.repr ⟨w, hw⟩ k • 1, mem_vectors.2 fun k => smul_mem _ _ (SetLike.one_mem_graded forms), ?_⟩
      simpa [hθ, -Basis.sum_repr] using congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    | succ e ih =>
      refine generated.spans e _ fun j w hw => ?_
      obtain ⟨v, hv, rfl⟩ := ih hw
      exact ⟨x j • v, mem_vectors.2 fun k => hx.raises j e _ (mem_vectors.1 hv k), smul _ _⟩
  have image (e : ℕ) : (free forms _ e).map θ = G e :=
    le_antisymm (map_le_iff_le_comap.2 fun v hv => by
      rw [mem_comap, hθ]
      exact sum_mem fun k _ => graded k e (mem_vectors.1 hv k)) (onto e)
  refine ⟨θ, smul, image, fun e v hv h0 => ?_⟩
  have count := finrank_map_add_finrank_inf_ker θ (free forms _ e)
  rw [image, finrank_vectors, Fintype.card_fin, dim e, Nat.add_eq_left, finrank_eq_zero] at count
  exact (mem_bot F).1 (count.le ⟨hv, h0⟩)

/-- A map that commutes with the variables commutes with the whole ring. -/
theorem commute_of_commute_variables {x : σ → R} (hx : Generates forms fun j => LinearMap.mulLeft F (x j))
    {A : End F M} (h : ∀ j, Commute A (ρ (x j))) (a : R) : Commute A (ρ a) := by
  let E := (Subalgebra.centralizer F {A}).comap ρ
  have mem (a : R) : a ∈ E ↔ Commute A (ρ a) := by simp [E, Subalgebra.mem_centralizer_iff, commute_iff_eq]
  have le (e : ℕ) : forms e ≤ E.toSubmodule := by
    induction e with
    | zero => exact ConnectedGrading.zero.trans_le (Submodule.one_le.2 E.one_mem)
    | succ e ih => exact hx.spans e _ fun j a ha => E.mul_mem ((mem _).2 (h j)) (ih ha)
  exact (mem a).1 (DirectSum.Decomposition.inductionOn forms E.zero_mem (fun b => le _ b.2) (fun _ _ => E.add_mem) a)

/-- In the coordinates `θ`, the map `A` is the matrix `B` of forms of degree `d`. -/
structure IsMatrixOf (forms : ℕ → Submodule F R) (θ : (Fin r → R) →ₗ[F] M) (B : Matrix (Fin r) (Fin r) R)
    (A : End F M) (d : ℕ) : Prop where
  degree : HasDegree forms B d
  apply : ∀ v, θ (B *ᵥ v) = A (θ v)

variable {θ : (Fin r → R) →ₗ[F] M} {A A' : End F M} {B B' : Matrix (Fin r) (Fin r) R} {d d' : ℕ}

theorem IsMatrixOf.mul (h : IsMatrixOf forms θ B A d) (h' : IsMatrixOf forms θ B' A' d') :
    IsMatrixOf forms θ (B * B') (A * A') (d + d') :=
  ⟨h.degree.mul h'.degree, fun v => by rw [← mulVec_mulVec, h.apply, h'.apply]; rfl⟩

namespace IsCoordinates
variable (hθ : IsCoordinates forms G ρ θ)
include hθ

/-- A graded endomorphism of a free module is a matrix of forms. -/
theorem exists_matrix (raises : Raises G A d) (linear : ∀ a, Commute A (ρ a)) : ∃ B, IsMatrixOf forms θ B A d := by
  have column (k : Fin r) : A (θ (Pi.single k 1)) ∈ (free forms (Fin r) d).map θ :=
    have unit := single_mem_vectors k (SetLike.one_mem_graded forms)
    (hθ.onto d).ge (raises.mem ((hθ.onto 0).le (mem_map_of_mem unit)) d.zero_add)
  choose w hw image using column
  refine ⟨of fun a k => w k a, fun a k => mem_vectors.1 (hw k) a, fun v => ?_⟩
  have left : (of fun a k => w k a) *ᵥ v = ∑ k, v k • w k := by ext; simp [mulVec, dotProduct, mul_comm]
  have right : v = ∑ k, v k • Pi.single k 1 := by ext; simp [Pi.single_apply]
  rw [left]
  conv_rhs => rw [right]
  simp only [map_sum, hθ.map_smul, image, (linear _).apply_comm]

theorem matrix_unique (h : IsMatrixOf forms θ B A d) (h' : IsMatrixOf forms θ B' A d) : B = B' := by
  ext a k
  have unit := single_mem_vectors k (SetLike.one_mem_graded forms)
  have := hθ.injective _ _ (sub_mem (h.degree.raises 0 _ unit) (h'.degree.raises 0 _ unit))
    (by rw [map_sub, act_apply, act_apply, h.apply, h'.apply, sub_self])
  simpa [sub_eq_zero] using congrFun this a

theorem commute (h : IsMatrixOf forms θ B A d) (h' : IsMatrixOf forms θ B' A' d') (comm : Commute A A') :
    Commute B B' :=
  hθ.matrix_unique (h.mul h') (by rw [comm.eq, add_comm]; exact h'.mul h)

theorem mul_eq_zero (h : IsMatrixOf forms θ B A d) (h' : IsMatrixOf forms θ B' A' d') (zero : A * A' = 0) :
    B * B' = 0 :=
  hθ.matrix_unique (h.mul h') ⟨fun _ _ => zero_mem _, by simp [zero]⟩

/-- The matrices have no larger a cokernel than the maps. -/
theorem cokerSeries_le [∀ e, FiniteDimensional F (G e)] {α : Type*} {A : α → End F M}
    {B : α → Matrix (Fin r) (Fin r) R} {d : α → ℕ} (h : ∀ i, IsMatrixOf forms θ (B i) (A i) (d i)) :
    cokerSeries (free forms (Fin r)) (fun i => act F (B i)) d ≼ cokerSeries G A d := fun e => by
  set I := images (free forms (Fin r)) (fun i => act F (B i)) d e
  have le : G e ⊓ images G A d e ≤ (free forms (Fin r) e ⊓ I).map θ :=
    inf_le_right.trans <| images_le fun i c he w hw => by
      obtain ⟨v, hv, rfl⟩ := (hθ.onto c).ge hw
      exact ⟨B i *ᵥ v, ⟨(h i).degree.raises.mem hv he, mem_images (A := fun i => act F (B i)) i hv he⟩, (h i).apply v⟩
  have images_le := (finrank_mono le).trans (finrank_map_le _ _)
  have same := finrank_map_add_finrank_inf_ker θ (free forms (Fin r) e)
  rw [hθ.onto, show free forms (Fin r) e ⊓ LinearMap.ker θ = ⊥ from
    eq_bot_iff.2 fun v hv => (mem_bot F).2 (hθ.injective e v hv.1 hv.2), finrank_bot] at same
  have := dimModulo_add_finrank_inf (G e) (images G A d e)
  have := dimModulo_add_finrank_inf (free forms (Fin r) e) I
  rw [coeff_cokerSeries, coeff_cokerSeries, Nat.cast_le]
  change dimModulo _ I ≤ dimModulo _ _
  omega

end IsCoordinates

/-! ## The two rings -/

open scoped IsMulCommutative in
/-- Commuting maps define an action of the polynomial ring. -/
theorem Poly.exists_action {n : ℕ} {x : Fin n → End F M} (comm : ∀ j l, Commute (x j) (x l)) :
    ∃ ρ : Poly F n →ₐ[F] End F M, ∀ j, ρ (MvPolynomial.X j) = x j := by
  let S := Algebra.adjoin F (Set.range x)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin F (by rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩ _; exact comm j l)
  exact ⟨S.val.comp (MvPolynomial.aeval fun j => ⟨x j, Algebra.subset_adjoin ⟨j, rfl⟩⟩), by simp⟩

/-- The maps `x j` make `G` a graded Rₙ-module that is generated in degree zero. -/
structure IsModuleModSquares {n : ℕ} (G : ℕ → Submodule F M) (x : Fin n → End F M) : Prop extends Generates G x where
  commute : ∀ j l, Commute (x j) (x l)
  mul_self : ∀ j, x j * x j = 0

/-- The free module Rₙʳ is such a module. -/
theorem isModuleModSquares_free (F : Type*) [Field F] (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsModuleModSquares (free (ModSquares.forms F n) ι) fun j : Fin n => act F (ModSquares.var F j • 1) where
  toGenerates := ModSquares.generates.free ι
  commute _ _ := commute_act (commute_scalar _ _)
  mul_self j := by rw [← act_mul, smul_mul_smul_comm, ModSquares.var_mul_self, zero_smul, act_zero]

/-- If such a module has the dimensions of Rₙʳ, then maps that commute with the variables are r × r matrices
over Rₙ. The matrices inherit the relations of the maps, and have no larger a cokernel. -/
theorem IsModuleModSquares.exists_matrices {n : ℕ} {x : Fin n → End F M} (hx : IsModuleModSquares G x)
    [∀ e, FiniteDimensional F (G e)] (dim : ∀ e, finrank F (G e) = r * n.choose e) (hr : 0 < r) {α : Type*}
    {A : α → End F M} {d : α → ℕ} (raises : ∀ i, Raises G (A i) (d i)) (linear : ∀ i j, Commute (A i) (x j)) :
    ∃ B : α → Matrix (Fin r) (Fin r) (ModSquares F n), (∀ i, HasDegree (ModSquares.forms F n) (B i) (d i)) ∧
      (∀ i l, Commute (A i) (A l) → Commute (B i) (B l)) ∧ (∀ i, A i * A i = 0 → B i * B i = 0) ∧
      (r : ℝ) • normalizedSeries (ModSquares.forms F n) B ≼ cokerSeries G A d := by
  obtain ⟨φ, hφ⟩ := Poly.exists_action hx.commute
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ModSquares F n →ₐ[F] End F M, ∀ j, ρ (ModSquares.var F j) = x j :=
    ⟨ModSquares.descend φ (by simpa only [hφ] using hx.mul_self), hφ⟩
  obtain ⟨θ, hθ⟩ := exists_coordinates (G := G) (ρ := ρ) (r := r) ModSquares.generates
    (by simpa only [hρ] using hx.toGenerates) (by simp [dim]) (by simp [dim, ModSquares.finrank_forms])
  choose B hB using fun i => hθ.exists_matrix (raises i)
    (commute_of_commute_variables ModSquares.generates (by simpa only [hρ] using linear i))
  refine ⟨B, fun i => (hB i).degree, fun i l => hθ.commute (hB i) (hB l), fun i => hθ.mul_eq_zero (hB i) (hB i), ?_⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  simpa only [← card_smul_normalizedSeries fun i => (hB i).degree, Fintype.card_fin] using hθ.cokerSeries_le hB

end Froberg
