import Toolkit.VisibleStructure.SymmetricBlocks.UniformSolutions
/-! Left inverses over a local ring: a matrix has one if its image over the residue field does, and elimination finds it. -/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix Factoring
open Fintype (card)
variable {R K n d : Type} [CommRing R] [Field K] [Fintype n] [Fintype d] [DecidableEq d] {ρ : ℕ}

/-- The matrix `X` has a left inverse. -/
def LeftInvertible (X : Matrix n d R) : Prop := ∃ Y : Matrix d n R, Y * X = 1

variable {X : Matrix n d R}

omit [Fintype d] in
theorem not_leftInvertible_zero [Nontrivial R] [Nonempty d] : ¬ LeftInvertible (0 : Matrix n d R) := fun ⟨Y, inverse⟩ => by
  simpa using congrFun (congrFun inverse (Classical.arbitrary d)) (Classical.arbitrary d)

theorem LeftInvertible.eq_zero (h : LeftInvertible X) (v : d → R) (zero : X *ᵥ v = 0) : v = 0 := by
  obtain ⟨Y, inverse⟩ := h
  rw [← one_mulVec v, ← inverse, ← mulVec_mulVec, zero, mulVec_zero]

omit [Fintype d] in
theorem LeftInvertible.map (h : LeftInvertible X) (φ : R →+* K) : LeftInvertible (X.map φ) :=
  let ⟨Y, inverse⟩ := h
  ⟨Y.map φ, by rw [← Matrix.map_mul, inverse]; simp⟩

theorem leftInvertible_of_pivots (h : HasPivots X) : LeftInvertible X :=
  let ⟨rows, invertible⟩ := h
  ⟨(X.submatrix rows id)⁻¹ * (1 : Matrix n n R).submatrix rows id, by
    rw [Matrix.mul_assoc, ← submatrix_eq_one_mul, nonsing_inv_mul _ invertible]⟩

/-! ## Passing to the residue field -/

/-- Over a field, a matrix is left-invertible when its columns are independent. -/
theorem leftInvertible_iff {X : Matrix n d K} : LeftInvertible X ↔ ∀ v, X *ᵥ v = 0 → v = 0 :=
  ⟨LeftInvertible.eq_zero, fun h => leftInvertible_of_pivots ((hasPivots_iff X).2 h)⟩

theorem pivots_of_residue {φ : R →+* K} (units : ∀ x, φ x ≠ 0 → IsUnit x) (h : LeftInvertible (X.map φ)) : HasPivots X := by
  obtain ⟨rows, invertible⟩ := (hasPivots_iff _).2 h.eq_zero
  exact ⟨rows, units _ (by rw [φ.map_det]; exact invertible.ne_zero)⟩

/-- Left-invertibility depends only on the image over the residue field. -/
theorem leftInvertible_map {φ : R →+* K} (units : ∀ x, φ x ≠ 0 → IsUnit x) : LeftInvertible (X.map φ) ↔ LeftInvertible X :=
  ⟨fun h => leftInvertible_of_pivots (pivots_of_residue units h), (·.map φ)⟩

theorem LeftInvertible.pivots (h : LeftInvertible X) (res : LocalWithResidue R ρ) : HasPivots X := by
  obtain ⟨K, _, _, φ, -, -, units⟩ := res.exists_field
  exact pivots_of_residue units (h.map φ)

variable [Finite R] [Fintype K]

omit [DecidableEq d] in
/-- The image of a uniform matrix is uniform. -/
theorem ex_residue {φ : R →+* K} (onto : Function.Surjective φ) (F : Matrix n d K → ℝ) :
    ((unif (Matrix n d R)).ex fun X => F (X.map φ)) = (unif _).ex F :=
  ex_unif_onto (fun X : Matrix n d R => X.map φ) (fun _ _ => by ext; simp)
    (fun X => ⟨X.map (Function.surjInv onto), by ext; simp [Function.surjInv_eq onto]⟩) F

/-! ## Probabilities -/

/-- A uniform matrix with `g` more rows than columns is left-invertible with probability `π_ρ(d, g)`. -/
theorem pr_leftInvertible (res : LocalWithResidue R ρ) {n d g : ℕ} (hn : n = d + g) :
    (unif (Matrix (Fin n) (Fin d) R)).pr LeftInvertible = spanProbability ρ d g := by
  have pivots := pr_hasPivots (m := Fin n) (n := Fin d) (k := g) res (by simpa using hn)
  rw [Fintype.card_fin] at pivots
  exact (pr_congr _ fun X => ⟨(·.pivots res), leftInvertible_of_pivots⟩).trans pivots

omit [DecidableEq d] [Field K] in
theorem card_matrix : (Nat.card (Matrix n d K) : ℝ) = (card K : ℝ) ^ (card n * card d) := by
  show (Nat.card (n → d → K) : ℝ) = _
  simp [pow_mul']

/-- A uniform matrix times a left-invertible one is uniform. -/
theorem LeftInvertible.pr_mul {m : Type} [Fintype m] {X : Matrix n d K} (h : LeftInvertible X) (Z : Matrix m d K) :
    (unif (Matrix m n K)).pr (· * X = Z) = ((card K : ℝ) ^ (card m * card d))⁻¹ := by
  obtain ⟨Y, inverse⟩ := h
  rw [← card_matrix]
  exact pr_of_onto (L := fun A : Matrix m n K => A * X) (fun _ _ => Matrix.add_mul ..)
    (fun Z => ⟨Z * Y, by simp [Matrix.mul_assoc, inverse]⟩) Z

/-! ## Finding a left inverse -/

/-- The map `inverse` returns a left inverse whenever there is one. -/
def FindsLeftInverses (inverse : Matrix n d R → Matrix d n R) : Prop := ∀ X, inverse X * X = 1 ↔ LeftInvertible X

/-- The steps that it takes for an `n × d` matrix, if inverting a ring element takes `c`. -/
def inverseSteps (n d c : ℕ) : ℕ := 10 * (n + d + 1) ^ 2 * (d + c + 2)

variable (n d) in
theorem leftInverse_program [Nonempty n] {B : Operations} [Arith B R] {c : ℕ} (res : LocalWithResidue R ρ)
    (inverts : Inverts B R c) :
    ∃ inverse : Matrix n d R → Matrix d n R,
      FindsLeftInverses inverse ∧ Computes B inverse (inverseSteps (card n) (card d) c) := by
  obtain ⟨gauss, program, correct⟩ := gauss_spec (k := n) (n := d) inverts res
  have assemble : Computes B (fun x : (d → n) × Matrix d d R => x.2 * (1 : Matrix n n R).submatrix x.1 id) _ :=
    Computes.id.snd.mulMat (Program.call₂ rows_program Computes.const Computes.id.fst)
  refine ⟨_, fun X => ⟨fun h => ⟨_, h⟩, fun h => ?_⟩, (Program.call assemble program).le (by unfold inverseSteps; cost)⟩
  rw [Matrix.mul_assoc, ← submatrix_eq_one_mul]
  exact mul_eq_one_comm.1 (correct X (h.pivots res))

end
end Toolkit.SymmetricBlocks
