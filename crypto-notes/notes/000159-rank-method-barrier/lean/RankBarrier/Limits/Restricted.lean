import RankBarrier.Limits.Descent
import RankBarrier.Limits.FiniteFields
import RankBarrier.Restricted

/-!
# Section 8 for non-commutative and multilinear circuits

The parameters of the recursion (7.1) are the coefficients of `Z₁` and one scalar, and its output has degree `d + 1` in them.
The recursion and the three ways of placing its words are the same over every field. This gives Theorem 8.5 for the three
models, and is what Corollaries 8.2 and 8.4 need.
-/

noncomputable section

namespace RankBarrier

open AddMonoidAlgebra
open MvPolynomial (monomialsOfDegree)

/-! ## The parameters of the recursion -/

namespace Slots

variable {L K : Type} [Field L] [Field K] {m n d l : ℕ} (π : Slots m d l) (φ : L →+* K)

/-- The recursion commutes with an extension of the field. -/
theorem map_run (k : ℕ) (Z : ℕ → WordTuple L m n) (e : ℕ) :
    mapRingHom _ (mapRingHom _ φ) (π.run k Z e) = π.run k (fun l => mapRingHom _ (mapRingHom _ φ) (Z l)) e := by
  have reads (e j left) (P : WordTuple L m n) :
      mapRingHom _ (mapRingHom _ φ) (π.read e j left P) = π.read e j left (mapRingHom _ (mapRingHom _ φ) P) := by
    simp only [read, π.proj_apply, map_sum, mapRingHom_single, coeff_mapRingHom]
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    obtain low | high := le_or_gt e k
    · rw [π.run_of_le low, π.run_of_le low]
    · simp only [π.run_of_lt high, next, map_sum, RingHom.map_mul, reads]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_Ioo] at hl
      rw [ih l hl.2, ih (e - l) (by omega)]

private theorem linear_tuples_eq_span : tuples m 4 (wordSpace K n 1) =
    .span K (.range fun x : monomialsOfDegree (Fin m) 4 × Fin n => single x.1.1 (word [x.2])) := by
  refine le_antisymm (tuples_le le_rfl ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => single_mem_tuples x.1.2 (word_mem_wordSpace rfl)))
  rintro μ hμ _ ⟨u, hu, rfl⟩
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hu
  exact Submodule.subset_span ⟨(⟨μ, hμ⟩, i), rfl⟩

end Slots

section

variable {L K ι : Type} [Field L] [Field K] [AddMonoid ι] {m n d l : ℕ} (φ : L →+* K)

private theorem extend_smul (c : L) (f : AddMonoidAlgebra L ι) : mapRingHom ι φ (c • f) = φ c • mapRingHom ι φ f :=
  AddMonoidAlgebra.ext (Finsupp.ext fun u => φ.map_mul c (f.coeff u))

theorem Slots.parametrized_outputs [NeZero m] (π : Slots m d l) (pos : 0 < d) :
    Parametrized φ (mapRingHom _ φ) (d + 1) (π.outputs L n) (π.outputs K n) := by
  obtain ⟨κ, _, Z₁, linear, covers, rational⟩ : Parametrized φ (mapRingHom _ (mapRingHom _ φ)) 1
      (tuples m 4 (wordSpace L n 1) : Set (WordTuple L m n)) (tuples m 4 (wordSpace K n 1)) := by
    rw [Slots.linear_tuples_eq_span, Slots.linear_tuples_eq_span]
    exact .span _ _ fun ξ => by simp only [map_sum, word, smul_single, mapRingHom_single, smul_eq_mul, mul_one]
  have degree : IsPolyMap d fun ξ : Option κ → K => π.output (Z₁ (ξ ∘ some)) :=
    (π.isPolyMap_run (fun _ => (linear.comp fun i => hasDegreeLE_apply (some i)).mono) pos).map (Tuple.entry K _)
  refine ⟨Option κ, inferInstance, fun ξ => ξ none • π.output (Z₁ (ξ ∘ some)), ?_, ?_, fun ξ => ?_⟩
  · exact (degree.map₂ (.term (hasDegreeLE_apply none) (1 : K)) (LinearMap.lsmul K _).flip).congr (by simp)
  · rintro _ ⟨c, Z, hZ, rfl⟩
    obtain ⟨ξ, rfl⟩ := covers hZ
    exact ⟨(Option.elim · c ξ), rfl⟩
  · obtain ⟨Z, hZ, eq⟩ := rational (ξ ∘ some)
    refine ⟨_, ⟨ξ none, Z, hZ, rfl⟩, ?_⟩
    rw [extend_smul, output, ← coeff_mapRingHom, π.map_run, eq]
    rfl

variable {φ} {x : ℕ → Fin n → AddMonoidAlgebra L ι} {x' : ℕ → Fin n → AddMonoidAlgebra K ι}

private theorem extend_placeWord (same : ∀ p i, mapRingHom ι φ (x p i) = x' p i) (p : ℕ) (u : List (Fin n)) :
    mapRingHom ι φ (placeWord x p u) = placeWord x' p u := by
  induction u generalizing p with
  | nil => exact map_one _
  | cons i u ih => rw [placeWord, placeWord, RingHom.map_mul, same, ih]

private theorem extend_place (same : ∀ p i, mapRingHom ι φ (x p i) = x' p i) (f : NCPolynomial (Fin n) L) :
    mapRingHom ι φ (place x 0 f) = place x' 0 (mapRingHom _ φ f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [LinearMap.map_zero, RingHom.map_zero]
  | add f g hf hg => simp only [LinearMap.map_add, RingHom.map_add, hf, hg]
  | single u c => rw [mapRingHom_single, place_single, place_single, extend_smul, extend_placeWord same]

end

/-! ## A model that is the same over every field -/

/-- Over each field `K`, the forms of degree `d` are placed on values `x K` from the inputs `S K`, and fill the space `W K`.
The values and the inputs do not change when the field is extended. -/
structure IsUniformPlacement {ι T : Type} [AddMonoid ι] [Grades T] {n : ℕ} (d : ℕ) (grade : ℕ → ℕ → T)
    (x : ∀ (K : Type) [Field K], ℕ → Fin n → AddMonoidAlgebra K ι)
    (S : ∀ (K : Type) [Field K], Set (T × AddMonoidAlgebra K ι))
    (W : ∀ (K : Type) [Field K], Set (AddMonoidAlgebra K ι)) : Prop where
  placement (K : Type) [Field K] : IsPlacement (x K) d grade (S K)
  fills (K : Type) [Field K] : W K = (wordSpace K n d).map (place (x K) 0)
  values {L K : Type} [Field L] [Field K] (φ : L →+* K) (p i) : mapRingHom ι φ (x L p i) = x K p i
  inputs {L K : Type} [Field L] [Field K] (φ : L →+* K) : S K ⊆ Prod.map id (mapRingHom ι φ) '' S L

namespace IsUniformPlacement

variable {F ι T : Type} [Field F] [AddMonoid ι] [Grades T] {C n d a : ℕ} {δ : ℝ} {grade : ℕ → ℕ → T}
  {x : ∀ (K : Type) [Field K], ℕ → Fin n → AddMonoidAlgebra K ι}
  {S : ∀ (K : Type) [Field K], Set (T × AddMonoidAlgebra K ι)} {W : ∀ (K : Type) [Field K], Set (AddMonoidAlgebra K ι)}

theorem isPolynomialFamily (h : IsUniformPlacement d grade x S W) (D : RecursionDesign C n d) (hd : 2 ≤ d) :
    IsPolynomialFamily (d + 1) fun K _ => D.cone (x K) :=
  fun _ _ _ _ φ => (D.slots.parametrized_outputs φ (by omega)).image _ _ (extend_place (h.values φ))

/-- The coordinates of an element of `W L` lie in `W F`. -/
theorem coordinate_mem (h : IsUniformPlacement d grade x S W) {L : Type} [Field L] [Algebra F L] (π : L →ₗ[F] F)
    {f : AddMonoidAlgebra L ι} (hf : f ∈ W L) : map π.toAddMonoidHom f ∈ W F := by
  rw [h.fills, wordSpace_eq_span_range, Submodule.map_span, ← Set.range_comp, SetLike.mem_coe,
    Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨c, rfl⟩ := hf
  refine ⟨fun u => π (c u), ?_⟩
  simp only [Function.comp_apply, place_word, ← extend_placeWord (h.values (algebraMap F L))]
  ext
  simp [Finsupp.finsetSum_apply, map_sum, mul_comm (c _), ← Algebra.smul_def, mul_comm (π _)]

/-- **Theorem 8.5,** in any model whose polynomials are the placed forms of degree `d`. -/
theorem finiteBarrier [Fintype F] (h : IsUniformPlacement d grade x S W) (D : RecursionDesign C n d) (hC : 19 ≤ C)
    (st : Statements.Standing n d a δ) (hq : a < Fintype.card F) {Easy : AddMonoidAlgebra F ι → Prop}
    (easy : ∀ {s : ℕ} {f}, Derives F s (S F) {(grade 0 d, f)} →
      s ≤ (C * Real.logb 2 (a * d / δ)) ^ 2 * kappa F a δ * (n * d) ^ C → Easy f) : FiniteBarrier F a δ W Easy := by
  refine IsEasyCone.finiteBarrier (X := fun K _ => D.cone (x K))
    (D.isEasyCone (h.placement _) st (h.fills _) (Easy := fun _ => True) fun _ _ => trivial)
    (h.isPolynomialFamily D st.two_le_d) st hq fun L _ _ _ π degree f hf => ⟨h.coordinate_mem π ?_, ?_⟩
  · rw [h.fills]
    exact sums_subset (D.cone_subset st.two_le_d) hf
  have kappa : 1 ≤ kappa F a δ := by linarith [four_le_kappa (F := F) st.a_pos st.δ_pos st.δ_lt_one]
  obtain ⟨s, small, derives⟩ := D.derives_sums (h.placement L) st.two_le_d kappa hf
  refine easy (derives.descend (h.inputs _) π) ?_
  have one_le : (1 : ℝ) ≤ RankBarrier.kappa F a δ * (n * d) ^ C := one_le_mul_of_one_le_of_one_le kappa <| by
    exact_mod_cast Nat.one_le_pow C _ (Nat.mul_pos st.n_pos (Nat.zero_lt_of_lt st.two_le_d))
  have log : 0 ≤ Real.logb 2 (a * d / δ) := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank F L)]
  rw [mul_assoc _ (RankBarrier.kappa F a δ)]
  generalize RankBarrier.kappa F a δ * (n * d) ^ C = size at small one_le ⊢
  generalize Real.logb 2 (a * d / δ) = ℓ at degree log ⊢
  calc _ = 20 * (s + 1) * (Module.finrank F L : ℝ) ^ 2 := by norm_cast
    _ ≤ 20 * (size + size) * (3 * ℓ) ^ 2 := by gcongr
    _ ≤ (19 * ℓ) ^ 2 * size := by linarith [mul_nonneg (sq_nonneg ℓ) (zero_le_one.trans one_le)]
    _ ≤ _ := by gcongr; exact_mod_cast hC

end IsUniformPlacement

/-! ## The three models -/

variable {n d : ℕ}

theorem isUniformPlacement_nc :
    IsUniformPlacement d (fun _ e => e) (fun _ _ _ => ncX) (fun K _ => ncInputs K n) (ncForms n d) where
  placement _ := isPlacement_ncX
  fills _ := ncForms_eq_map
  values _ _ _ := by simp [ncX]
  inputs _ := Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, by simp [ncX]⟩

private theorem isUniformPlacement_byPosition {σ : Type} {y : ∀ (K : Type) [Field K], Fin d → Fin n → MvPolynomial σ K}
    {W : ∀ (K : Type) [Field K], Set (MvPolynomial σ K)}
    (fills : ∀ {K : Type} [Field K], W K = (wordSpace K n d).map (place (byPosition (y K)) 0))
    (same : ∀ {L K : Type} [Field L] [Field K] (φ : L →+* K) p i, mapRingHom _ φ (y L p i) = y K p i) :
    IsUniformPlacement d (interval d) (fun K _ => byPosition (y K)) (fun K _ => positionInputs (y K)) W where
  placement _ := isPlacement_byPosition _
  fills _ := fills
  values φ p i := by unfold byPosition; split <;> simp [same]
  inputs φ := Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, by simp [same]⟩

theorem isUniformPlacement_setMultilinear : IsUniformPlacement d (interval d) (fun K _ => byPosition (setVariable K))
    (fun K _ => positionInputs (setVariable K)) (setMultilinearForms n d) :=
  isUniformPlacement_byPosition setMultilinearForms_eq_map fun _ _ _ => by simp [mapRingHom_eq_map, setVariable]

theorem isUniformPlacement_multilinear : IsUniformPlacement d (interval d) (fun K _ => byPosition (oneOrVariable K))
    (fun K _ => positionInputs (oneOrVariable K)) (multilinearPolynomials d) :=
  isUniformPlacement_byPosition multilinearPolynomials_eq_map fun _ _ _ => by simp [mapRingHom_eq_map, oneOrVariable]

/-- **Theorem 8.5 for the three models of Theorem 7.1.** -/
theorem finiteBarrier_restricted : ∃ C₀ : ℕ, ∀ C ≥ C₀, ∀ (F : Type) [Field F] [Fintype F] (n d a : ℕ) (δ : ℝ),
    Statements.Standing n d a δ → a < Fintype.card F →
    let factor := (C * Real.logb 2 (a * d / δ)) ^ 2 * kappa F a δ
    FiniteBarrier F a δ (ncForms n d) (HasNCCircuit (factor * (n * d) ^ C)) ∧
    FiniteBarrier F a δ (setMultilinearForms n d) (HasSetMultilinearCircuit (factor * (n * d) ^ C)) ∧
    FiniteBarrier F a δ (multilinearPolynomials d) (HasMultilinearCircuit (factor * (2 * d) ^ C)) := by
  obtain ⟨C₀, design⟩ := exists_recursionDesign
  refine ⟨C₀ + 19, fun C hC F _ _ n d a δ st hq => ?_⟩
  obtain ⟨D⟩ := design C (by omega) n d st.n_pos st.two_le_d
  obtain ⟨D₂⟩ := design C (by omega) 2 d one_le_two st.two_le_d
  exact ⟨isUniformPlacement_nc.finiteBarrier D (by omega) st hq Derives.hasNCCircuit,
    isUniformPlacement_setMultilinear.finiteBarrier D (by omega) st hq Derives.hasSetMultilinearCircuit,
    isUniformPlacement_multilinear.finiteBarrier D₂ (by omega) { st with n_pos := one_le_two } hq
      Derives.hasMultilinearCircuit⟩

end RankBarrier
