import DeterminantPCP.Arithmetization.Equations
import DeterminantPCP.Minors.Certificate
import DeterminantPCP.Minors.Space

/-!
# From the equations to one identity

Each unknown is named by a point of the cube in `V`, so each equation sits at a point of the larger cube in `V³`. Extending the
coefficients by minors collects all the equations in one function `Φ_A`. They have a solution exactly when some `A` and `G`
satisfy `Φ_A = ⟨Z, G⟩`, and then `A` and `G` can be taken to have constant degree (Sections 3.1, 8.1 and 8.2).
-/

noncomputable section

namespace DeterminantPCP

open Matrix

variable {F σ κ E U : Type} [Field F] [DecidableEq σ]

/-- The coordinates of a point of the cube. -/
def corner (S : Finset σ) : σ ⊕ κ → F := Sum.elim (fun i => if i ∈ S then 1 else 0) 0

/-- The equations `Z` of the cube in `V³`: `x² - x` for a diagonal entry, and `w` for any other coordinate. -/
def cubeEquation (M : Fin 3 → σ ⊕ κ → F) : Fin 3 × (σ ⊕ κ) → F
  | (b, .inl i) => M b (.inl i) * M b (.inl i) - M b (.inl i)
  | (b, .inr k) => M b (.inr k)

theorem cubeEquation_corner (S : Fin 3 → Finset σ) : cubeEquation (fun b => (corner (S b) : σ ⊕ κ → F)) = 0 := by
  ext ⟨b, i | k⟩
  · by_cases h : i ∈ S b <;> simp [cubeEquation, corner, h]
  · rfl

omit [DecidableEq σ] in
theorem degreeAlong_coordinate (b : Fin 3) (k : σ ⊕ κ) (h : Fin 3 → σ ⊕ κ → F) : DegreeAlong F (fun M => M b k) 1 h :=
  .of_affine fun _ => ⟨h b k, fun _ => rfl⟩

variable [Fintype κ] (B : σ × σ → κ → F)

/-- A triple of points, as a block-diagonal matrix. -/
def blockMatrix (M : Fin 3 → σ ⊕ κ → F) : Matrix (σ × Fin 3) (σ × Fin 3) F := blockDiagonal fun b => toMatrix B (M b)

theorem toMatrix_corner (S : Finset σ) : toMatrix B (corner S) = cube S := by
  ext i j
  simp [toMatrix, corner, cube, diagonal_apply]

theorem toMatrix_line (x h : σ ⊕ κ → F) (t : F) : toMatrix B (x + t • h) = toMatrix B x + t • toMatrix B h := by
  ext i j
  by_cases same : i = j <;> simp [toMatrix, same, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm t]

theorem DegreeAlong.blockMatrix {f : Matrix (σ × Fin 3) (σ × Fin 3) F → F} {d : ℕ} {h : Fin 3 → σ ⊕ κ → F}
    (hf : DegreeAlong F f d (blockMatrix B h)) : DegreeAlong F (fun M => f (blockMatrix B M)) d h := fun M => by
  have line (t : F) :
      DeterminantPCP.blockMatrix B (M + t • h) = DeterminantPCP.blockMatrix B M + t • DeterminantPCP.blockMatrix B h := by
    ext p p'
    by_cases same : p.2 = p'.2 <;> simp [DeterminantPCP.blockMatrix, blockDiagonal_apply, toMatrix_line, same]
  simpa only [line] using hf (DeterminantPCP.blockMatrix B M)

variable [Fintype σ] [Fintype E] (Q : Equations F E U) (name : U → Finset σ)

theorem blockMatrix_corner (S : Fin 3 → Finset σ) : blockMatrix B (fun b => corner (S b)) = cube (blocks S) := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  by_cases same : b = b' <;> simp [blockMatrix, toMatrix_corner, blockDiagonal_apply, cube, diagonal_apply, blocks, same]

/-- The coefficient of the term `T` in the equation at a point `S` of the larger cube. It is zero if there is none. -/
def coefficientAt (T : Fin 5) (S : Finset (σ × Fin 3)) : F :=
  ∑ e, if blocks (fun b => name (Q.unknown e b)) = S then Q.coefficient e T else 0

/-- **The identity (3.1).** -/
def identity : Identity F (σ ⊕ κ → F) (Fin 3 × (σ ⊕ κ)) where
  P M T := extension (coefficientAt Q name T) (blockMatrix B M)
  Z := cubeEquation

/-- At a point of the cube, `Φ_A` is the left side of the equation that sits there. -/
theorem identity_corner (A : (σ ⊕ κ → F) → F) (S : Fin 3 → Finset σ) :
    (identity B Q name).Φ A (fun b => corner (S b)) = ∑ e, if (fun b => name (Q.unknown e b)) = S then
      ∑ T, Q.coefficient e T * ∏ b ∈ term T, A (corner (name (Q.unknown e b))) else 0 := by
  simp only [Identity.Φ, identity, blockMatrix_corner, extension_cube, coefficientAt, Finset.sum_mul,
    blocks_bijective.1.eq_iff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with here
  · rw [← here]
  · simp

variable {Q name}

/-- **Restriction to the cube.** Any solution of the identity solves the equations, whether or not it is made of minors. -/
theorem solvedBy_of_identity (distinct : Function.Injective Q.unknown) (names : Function.Injective name) {A G}
    (solved : (identity B Q name).SolvedBy A G) : Q.SolvedBy fun w => A (corner (name w)) := fun e => by
  have here := solved fun b => corner (name (Q.unknown e b))
  rw [identity_corner, Finset.sum_eq_single_of_mem e (Finset.mem_univ e) fun e' _ ne =>
    ite_eq_right fun same => ne (distinct (funext fun b => names (congrFun same b)))] at here
  simpa [identity, cubeEquation_corner] using here

variable {B} {H : Law (σ ⊕ κ → F)} (rankOne : ∀ h ∈ H.support, (toMatrix B h).rank ≤ 1)
include rankOne

/-- The verifier's functions have low degree, because it makes them from minors. -/
theorem identity_lowDegree : (identity B Q name).LowDegree H := fun h hh => by
  refine ⟨.pi fun T => .blockMatrix B (degreeAlong_extension _ fun I C => ?_), .pi ?_⟩
  · exact degreeAlong_minor_blockDiagonal I C fun b => rankOne _ (hh b)
  · rintro ⟨b, i | k⟩
    · have entry := degreeAlong_coordinate b (.inl i) h
      exact (entry.mul entry).sub (entry.mono one_le_two)
    · exact (degreeAlong_coordinate b (.inr k) h).mono one_le_two

/-- Lemma 6.6 applies to `V³`, whose directions have rank at most three. -/
theorem cubeEquations : CubeEquations (blockMatrix B) cubeEquation {h | ∀ b, h b ∈ H.support} 3 := by
  classical
  refine ⟨fun I C h hh => .blockMatrix B (degreeAlong_minor_blockDiagonal I C fun b => rankOne _ (hh b)),
    fun (i, b) h _ => ?_, fun (i, b) => ?_, fun (i, b) (j, b') ne => ?_⟩
  · exact ((degreeAlong_coordinate b (.inl i) h).mono (by omega)).congr (by simp [blockMatrix, toMatrix])
  · exact (Certified.coordinate (b, Sum.inl i)).congr (by simp [blockMatrix, toMatrix, cubeEquation])
  · by_cases same : b = b'
    · refine (Certified.sum Finset.univ fun k _ => (Certified.coordinate (b, Sum.inr k)).const_mul (B (i, j) k)).congr ?_
      simp [blockMatrix, toMatrix, cubeEquation, same, show i ≠ j by simpa [same] using ne]
    · exact Certified.zero.congr (by simp [blockMatrix, blockDiagonal_apply, same])

/-- **The honest prover** extends a solution by minors, which gives `A`, and takes `G` from Lemma 6.6. -/
theorem identity_hasLowDegreeSolution (names : Function.Injective name) {a : U → F} (solved : Q.SolvedBy a) :
    (identity B Q name).HasLowDegreeSolution H := by
  let witness : Finset σ → F := Function.extend name a 0
  let A (x : σ ⊕ κ → F) := extension witness (toMatrix B x)
  choose c hc using fun T => exists_combination_blockDiagonal witness (term T)
  have products (M) : (identity B Q name).Φ A M =
      ∑ p : _ × _, (∑ T, multilinearCoeff (coefficientAt Q name T) p.1 * c T p.2) *
        (principalMinor p.1 (blockMatrix B M) * principalMinor p.2 (blockMatrix B M)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [show ∏ b ∈ term T, A (M b) = combination (c T) (blockMatrix B M) from hc T _]
    simp only [identity, extension, combination, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  have vanishes (S : Fin 3 → Finset σ) : (identity B Q name).Φ A (fun b => corner (S b)) = 0 := by
    have restricts (w : U) : A (corner (name w)) = a w := by
      simp only [A, toMatrix_corner, extension_cube, witness, names.extend_apply]
    simp only [identity_corner, restricts, solved _, ite_self, Finset.sum_const_zero]
  obtain ⟨G, holds, degree⟩ := (cubeEquations rankOne).certificate _ products <| blocks_bijective.2.forall.2 fun S =>
    ⟨_, blockMatrix_corner B S, cubeEquation_corner S, vanishes S⟩
  refine ⟨A, G, holds, fun h hh x => ?_, degree⟩
  simpa only [A, toMatrix_line] using
    degreeAlong_extension witness (fun I C => degreeAlong_minor I C (rankOne h hh)) (toMatrix B x)

end DeterminantPCP
