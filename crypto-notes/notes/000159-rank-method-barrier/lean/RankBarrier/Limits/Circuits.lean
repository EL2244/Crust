import RankBarrier.Circuits
import RankBarrier.Limits.Descent
import RankBarrier.Limits.FiniteFields

/-!
# Section 8 for circuits, formulas and depth four

Each of the three cones of Section 6 is the set of outputs of one circuit, whose parameters are the coefficients of the forms
at its inputs. The output has degree at most `d` in them. For circuits this gives the barrier over finite fields.
-/

namespace RankBarrier

open MvPolynomial
open AddMonoidAlgebra (single mapRingHom)

variable {n d a : ℕ} {δ : ℝ}

/-- The recursion by halving has degree `d` in the parameters of its leaves. -/
theorem Parametrized.halvingCone {L K U V : Type} [Field L] [Field K] [Ring U] [Module L U] [Ring V] [Module K V]
    {φ : L →+* K} {μ : U →+* V} {Y : Submodule L U} {Y' : Submodule K V} {γ : U →ₗ[L] U →ₗ[L] U} {β : V →ₗ[K] V →ₗ[K] V}
    (leaves : Parametrized φ μ 1 Y Y') (comm : ∀ y y', μ (γ y y') = β (μ y) (μ y')) (k : ℕ) (hd : 1 ≤ d) :
    Parametrized φ μ d (halvingCone k γ Y d) (halvingCone k β Y' d) := by
  refine halving_induction ?_ (fun e he ih ih' => ?_) d hd
  · rwa [halvingCone_one, halvingCone_one]
  · rw [halvingCone_of_two_le he, halvingCone_of_two_le he]
    exact ((ih.image2 ih' (γ · ·) β comm).sums ⟨0, zero_mem_halvingCone, 0, zero_mem_halvingCone, (β 0).map_zero⟩
      k).mono (by omega) subset_rfl subset_rfl

theorem isPolynomialFamily_formulaCone (hd : 1 ≤ d) : IsPolynomialFamily (d + 1) (formulaCone n d) := fun L K _ _ φ =>
  (Parametrized.halvingCone (Y := homogeneousSubmodule (Fin n) L 1) (Y' := homogeneousSubmodule (Fin n) K 1)
    (γ := LinearMap.mul L _) (β := LinearMap.mul K _) (isPolynomialFamily_forms n 1 L K φ) (mapRingHom _ φ).map_mul _
    hd).mono d.le_succ subset_rfl subset_rfl

theorem isPolynomialFamily_productCone (b : ℕ) (hd : 1 ≤ d) : IsPolynomialFamily (d + 1) (productCone n d b) := by
  intro L K _ _ φ
  refine Parametrized.mono ?_ d.le_succ subset_rfl subset_rfl
  fun_induction productCone n d b K with
  | case1 d large ih ih' =>
    rw [productCone, ite_eq_left large]
    exact ((ih (by omega)).image2 (ih' (by omega)) (· * ·) (LinearMap.mul K _) (mapRingHom _ φ).map_mul).mono (by omega)
      subset_rfl subset_rfl
  | case2 d small =>
    rw [productCone, ite_eq_right small]
    exact (isPolynomialFamily_forms n d L K φ).mono hd subset_rfl subset_rfl

/-- Tuples of linear forms are parametrized by their coefficients. -/
private theorem parametrized_linear_tuples {L K : Type} [Field L] [Field K] (φ : L →+* K) (m k : ℕ) :
    Parametrized φ (mapRingHom (Fin m →₀ ℕ) (mapRingHom (Fin n →₀ ℕ) φ)) 1
      (formTuples L n m k 1) (formTuples K n m k 1) := by
  have span (F : Type) [Field F] : formTuples F n m k 1 =
      .span F (Set.range fun x : monomialsOfDegree (Fin m) k × Fin n => single x.1.1 (X x.2)) := by
    refine le_antisymm (tuples_le homogeneousSubmodule_one_eq_span_X.le ?_)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => single_mem_tuples x.1.2 (isHomogeneous_X F x.2)))
    rintro μ hμ _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(⟨μ, hμ⟩, i), rfl⟩
  rw [span L, span K, mapRingHom_eq_map φ]
  refine .span _ _ fun ξ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.mapRingHom_single, smul_eq_C_mul,
    smul_eq_C_mul, RingHom.map_mul, map_C, map_X]

/-- The operation `P * Q` is the same over every ring. -/
private theorem map_star {L K A B J : Type} [Field L] [Field K] [Ring A] [Algebra L A] [Ring B] [Algebra K B] [Fintype J]
    {m : ℕ} (π : Packing m J) (μ : A →+* B) (P Q : Tuple m A) :
    mapRingHom _ μ (π.star L P Q) = π.star K (mapRingHom _ μ P) (mapRingHom _ μ Q) := by
  simp only [Packing.star_apply, Packing.proj_apply, map_sum, RingHom.map_mul, AddMonoidAlgebra.mapRingHom_single,
    AddMonoidAlgebra.coeff_mapRingHom]

theorem isPolynomialFamily_circuitCone (hd : 1 ≤ d) : IsPolynomialFamily (d + 1) (circuitCone n d) := by
  intro L K _ _ φ
  have tuples := (parametrized_linear_tuples (n := n) φ (Sharing.m n) 4).halvingCone (map_star (Sharing.packing n) _) 15 hd
  exact (tuples.mono d.le_succ subset_rfl subset_rfl).image _ _ fun _ => rfl

/-- **Theorem 8.5 for homogeneous circuits.** -/
theorem finiteBarrier_circuits {F : Type} [Field F] [Fintype F] (h : Statements.Standing n d a δ) (hq : a < Fintype.card F) :
    FiniteBarrier F a δ (forms n d)
      (HasHomogeneousCircuit ((10 ^ 8 * Real.logb 2 (a * d / δ)) ^ 2 * kappa F a δ * n ^ 3 * d ^ 5)) := by
  have hd := one_le_two.trans h.two_le_d
  have hκ := four_le_kappa (F := F) h.a_pos h.δ_pos h.δ_lt_one
  refine IsEasyCone.finiteBarrier (W := forms n d) (family := isPolynomialFamily_circuitCone hd)
    (isEasyCone_circuits h) h hq fun L _ _ _ π small f hf => ?_
  obtain ⟨s, size, overL⟩ := derives_of_mem_sums_circuitCone h.n_pos hd (by linarith) hf
  have overF := overL.descend (S := Set.range fun i => (1, (X i : MvPolynomial (Fin n) F)))
    (Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, by simp [mapRingHom_eq_map]⟩) π
  refine ⟨overF.mem_grade (homogeneousSubmodule (Fin n) F) (Set.forall_mem_range.2 fun i => isHomogeneous_X F i)
    (fun _ _ _ (e : _ = _) _ hf _ hg => e ▸ IsHomogeneous.mul hf hg) _ rfl, overF.hasHomogeneousCircuit ?_⟩
  have one : 1 ≤ kappa F a δ * n ^ 3 * d ^ 5 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (Nat.one_le_cast.2 h.n_pos)))
    (one_le_pow₀ (Nat.one_le_cast.2 hd))
  push_cast
  calc _ ≤ 10 ^ 16 / 9 * (kappa F a δ * n ^ 3 * d ^ 5) * (3 * Real.logb 2 (a * d / δ)) ^ 2 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg _) small 2) (sq_nonneg _) (by linarith)
    _ = _ := by ring

end RankBarrier
