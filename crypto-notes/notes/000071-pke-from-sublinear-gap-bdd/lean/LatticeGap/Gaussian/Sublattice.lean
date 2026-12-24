import LatticeGap.Gaussian.Forms
/-! # Sublattices and their bases -/
noncomputable section
namespace LatticeGap
open Matrix Module Submodule

variable {ι μ : Type} {j : ℕ} {K : Type} [Field K]

/-- The lattice vectors that lie in a subspace, over the reals or modulo a prime. -/
def pointsOf (V : Submodule K (ι → K)) : Submodule ℤ (ι → ℤ) :=
  (V.restrictScalars ℤ).comap ((Algebra.linearMap ℤ K).compLeft ι)

theorem mem_pointsOf {V : Submodule K (ι → K)} {y : ι → ℤ} : y ∈ pointsOf V ↔ ofInt y ∈ V := .rfl

variable (K) in
/-- The span of a tuple of lattice vectors, over the reals or modulo a prime. -/
def spanOf (Y : μ → ι → ℤ) : Submodule K (ι → K) := span K (Set.range fun a => ofInt (Y a))

theorem spanOf_le {Y : μ → ι → ℤ} {V : Submodule K (ι → K)} : spanOf K Y ≤ V ↔ ∀ a, Y a ∈ pointsOf V :=
  span_le.trans Set.range_subset_iff

theorem spanOf_cons (y : ι → ℤ) (Y : Fin j → ι → ℤ) :
    spanOf K (Fin.cons y Y : Fin (j + 1) → ι → ℤ) = spanOf K Y ⊔ span K {ofInt y} :=
  eq_of_forall_ge_iff fun V => by
    simp only [spanOf_le, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, sup_le_iff, span_le,
      Set.singleton_subset_iff]
    exact and_comm

theorem ofInt_combination (z : Fin j → ℤ) (B : Matrix (Fin j) ι ℤ) :
    (ofInt (z ᵥ* B) : ι → K) = ofInt z ᵥ* B.map Int.cast :=
  funext fun i => by simp [vecMul, dotProduct]

variable (K) in
/-- The rows of `B` are linearly independent over `K`. -/
abbrev IndependentRows (B : Matrix (Fin j) ι ℤ) : Prop := LinearIndependent K fun a => (ofInt (B a) : ι → K)

variable {B : Matrix (Fin j) ι ℤ}

theorem independentRows_iff : IndependentRows K B ↔ finrank K (spanOf K B) = j :=
  linearIndependent_iff_card_eq_finrank_span.trans (by rw [Fintype.card_fin]; exact eq_comm)

theorem IndependentRows.injective_map (h : IndependentRows K B) :
    Function.Injective (B.map (Int.cast : ℤ → K)).vecMulLinear :=
  vecMul_injective_iff.2 h

/-- The rank of a tuple can be read off from its coordinates. -/
theorem IndependentRows.finrank_spanOf (h : IndependentRows K B) (Z : μ → Fin j → ℤ) :
    finrank K (spanOf K fun a => Z a ᵥ* B) = finrank K (spanOf K Z) := by
  have image : (spanOf K fun a => Z a ᵥ* B) = (spanOf K Z).map (B.map (Int.cast : ℤ → K)).vecMulLinear := by
    simp only [spanOf, ofInt_combination]
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [image, (equivMapOfInjective _ h.injective_map (spanOf K Z)).finrank_eq]

/-- The rows of `B` are a basis of the sublattice `X`. -/
structure IsBasisOf (B : Matrix (Fin j) ι ℤ) (X : Submodule ℤ (ι → ℤ)) : Prop where
  independent : IndependentRows ℝ B
  mem_iff : ∀ y, y ∈ X ↔ ∃ z, z ᵥ* B = y

variable {X : Submodule ℤ (ι → ℤ)}

theorem IsBasisOf.row_mem (h : IsBasisOf B X) (a : Fin j) : B a ∈ X :=
  (h.mem_iff _).2 ⟨Pi.single a 1, single_one_vecMul a B⟩

variable [Fintype ι]

/-- Integer vectors are independent over the reals if they are so over the integers. -/
theorem independentRows_iff_int : IndependentRows ℝ B ↔ LinearIndependent ℤ B.row :=
  linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℝ) (v := B.row)

theorem IndependentRows.injective (h : IndependentRows ℝ B) : Function.Injective fun z : Fin j → ℤ => z ᵥ* B :=
  vecMul_injective_iff.2 (independentRows_iff_int.1 h)

theorem finrank_spanOf_cons {y : ι → ℤ} {Y : Fin j → ι → ℤ} (h : y ∉ pointsOf (spanOf K Y)) :
    finrank K (spanOf K (Fin.cons y Y : Fin (j + 1) → ι → ℤ)) = finrank K (spanOf K Y) + 1 := by
  rw [spanOf_cons, finrank_sup_span_singleton (mt mem_pointsOf.2 h)]

/-- Every sublattice has a basis, since `ℤ` is a principal ideal domain. -/
theorem exists_isBasisOf (X : Submodule ℤ (ι → ℤ)) : ∃ (j : ℕ) (B : Matrix (Fin j) ι ℤ), IsBasisOf B X := by
  obtain ⟨j, b⟩ := X.basisOfPid (Pi.basisFun ℤ ι)
  refine ⟨j, .of fun a => (b a).val,
    independentRows_iff_int.2 (b.linearIndependent.map' X.subtype X.ker_subtype), fun y => ?_⟩
  exact b.mem_submodule_iff'.trans (exists_congr fun z => by rw [vecMul_eq_sum]; exact eq_comm)

/-- A sublattice that contains a tuple and lies in its span has a basis with as many vectors as the tuple's rank. -/
theorem exists_isBasisOf_of_spans (X : Submodule ℤ (ι → ℤ)) {Y : μ → ι → ℤ} (mem : ∀ a, Y a ∈ X)
    (le : X ≤ pointsOf (spanOf ℝ Y)) (rank : finrank ℝ (spanOf ℝ Y) = j) :
    ∃ B : Matrix (Fin j) ι ℤ, IsBasisOf B X := by
  obtain ⟨r, B, hB⟩ := exists_isBasisOf X
  choose Z hZ using fun a => (hB.mem_iff _).1 (mem a)
  have upper : r ≤ j := (independentRows_iff.1 hB.independent).ge.trans
    ((Submodule.finrank_mono (spanOf_le.2 fun a => le (hB.row_mem a))).trans rank.le)
  have lower : j ≤ r := by
    rw [← rank, ← funext hZ, hB.independent.finrank_spanOf]
    simpa using Submodule.finrank_le (spanOf ℝ Z)
  obtain rfl := upper.antisymm lower
  exact ⟨B, hB⟩

/-- The Gram matrix of the lattice vectors whose coordinates are the rows of `B`. -/
def subGram (S : Matrix ι ι ℝ) (B : Matrix (Fin j) ι ℤ) : Matrix (Fin j) (Fin j) ℝ :=
  B.map (Int.cast : ℤ → ℝ) * S * (B.map (Int.cast : ℤ → ℝ))ᵀ

variable {S : Matrix ι ι ℝ}

theorem quad_subGram (z : Fin j → ℤ) : quad (subGram S B) (ofInt z) = quad S (ofInt (z ᵥ* B)) := by
  rw [subGram, quad_mul_mul_transpose, ofInt_combination]

theorem posDef_subGram (hS : S.PosDef) (hB : IndependentRows ℝ B) : (subGram S B).PosDef :=
  hS.mul_mul_conjTranspose_same hB.injective_map

end LatticeGap
