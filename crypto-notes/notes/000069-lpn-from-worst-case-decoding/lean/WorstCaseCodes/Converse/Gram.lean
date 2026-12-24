import WorstCaseCodes.Converse.LowRank
import WorstCaseCodes.Converse.Matrices

/-!
# Lemma 4.3: a noisy Gram matrix looks like a uniform symmetric matrix

The paper replaces the rows of `Vᵀ V + N` one at a time. We change the basis instead. If `V` has `2 t + 1` rows, then
`Vᵀ V` is distributed like `R + Rᵀ + d dᵀ`, where `R` is a sum of `t` random products `x yᵀ` and `d` is a uniform vector.
The noise is `N = E + Eᵀ`. We know from `LowRank` that `R + E` looks uniform, and a uniform `R` makes `R + Rᵀ + d dᵀ` a
uniform symmetric matrix.

On this route `V` has `10 k + 1` rows in place of the paper's `2 k`, and the rate of `N` is nearly `2 τ` in place of `τ`.
-/

noncomputable section
namespace WorstCaseCodes.Gram
open Complexity Cryptography Cryptography.Noise Finset Matrix

variable {ℓ k t S T : ℕ} {τ ε : ℝ}

/-- The matrix `Vᵀ V`, for a uniform `V` with `t` rows. -/
def gram (ℓ t : ℕ) : Law (Square ℓ) := law fun V : Matrix (Fin t) (Fin ℓ) F2 => Vᵀ * V

/-- The matrix `d dᵀ`, for a uniform vector `d`. -/
def outerSquare (ℓ : ℕ) : Law (Square ℓ) := law fun d : Str ℓ => vecMulVec d d

def symmetrize (R : Square ℓ) : Square ℓ := R + Rᵀ

/-- The symmetric noise `N`, which is zero on the diagonal. -/
def symmetricNoise (ℓ : ℕ) (τ : ℝ) : Law (Square ℓ) := (noiseMatrix ℓ τ).map symmetrize

theorem symmetrize_apply (R : Square ℓ) (i j : Fin ℓ) : symmetrize R i j = R i j + R j i := rfl

theorem symmetrize_add (R R' : Square ℓ) : symmetrize (R + R') = symmetrize R + symmetrize R' :=
  add_add_add_comm R R' Rᵀ R'ᵀ

/-! ## The change of basis -/

theorem gram_eq_nsmul : gram ℓ t = t • outerSquare ℓ := by
  rw [outerSquare, nsmul_law]
  exact law_congr fun V => Matrix.ext fun i j => by simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]

/-- The outer squares of `d + x`, `d + y` and `d + x + y` add up to `x yᵀ + y xᵀ + d dᵀ`. -/
theorem three_outerSquares : outerSquare ℓ + outerSquare ℓ + outerSquare ℓ = (rankOne ℓ).map symmetrize + outerSquare ℓ := by
  have mix : (law fun (((x, y), d) : (Str ℓ × Str ℓ) × Str ℓ) => ((d + x, d + y), d + x + y)) = unif _ := by
    refine law_additive (fun ((_, _), _) ((_, _), _) => ?_) fun ((a, b), c) => ⟨((c - b, c - a), a + b - c), ?_⟩
    all_goals refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp only [Prod.mk_add_mk] <;> ring
  simp only [outerSquare, rankOne, law_map, law_add_law]
  rw [← law_comp mix]
  refine law_congr fun ((x, y), d) => Matrix.ext fun i j => ?_
  have bits : ∀ x x' y y' d d' : F2,
      (d + x) * (d' + x') + (d + y) * (d' + y') + (d + x + y) * (d' + x' + y') = x * y' + x' * y + d * d' := by decide
  exact bits (x i) (x j) (y i) (y j) (d i) (d j)

theorem gram_odd (t : ℕ) : gram ℓ (2 * t + 1) = (lowRank ℓ t).map symmetrize + outerSquare ℓ := by
  rw [gram_eq_nsmul, lowRank, nsmul_map_of_additive _ _ symmetrize_add]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, succ_nsmul, succ_nsmul, ih, succ_nsmul _ t,
      add_assoc _ ((rankOne ℓ).map symmetrize), ← three_outerSquares]
    simp only [add_assoc]

/-! ## Uniform symmetric matrices -/

theorem exists_symmetrize_add_diagonal {A : Square ℓ} (symmetric : A.IsSymm) :
    ∃ R, symmetrize R + diagonal (fun i => A i i) = A := by
  refine ⟨of fun i j => if j < i then A i j else 0, Matrix.ext fun i j => ?_⟩
  rcases lt_trichotomy i j with lt | rfl | gt
  · simp [symmetrize_apply, lt, lt.ne, lt.not_gt, symmetric.apply i j]
  · simp [symmetrize_apply]
  · simp [symmetrize_apply, gt, gt.ne', gt.not_gt]

theorem randomSymmetric_eq_add_diagonal :
    randomSymmetric ℓ = law fun p : Square ℓ × Str ℓ => symmetrize p.1 + diagonal p.2 := by
  refine law_eq_of_same_range (fun _ _ => rfl) (fun p q => ?_) (fun A => ?_) fun (R, d) => ⟨⟨_, ?_⟩, rfl⟩
  · rw [add_add_add_comm, ← symmetrize_add, diagonal_add]
    rfl
  · obtain ⟨R, hR⟩ := exists_symmetrize_add_diagonal A.2
    exact ⟨(R, _), hR⟩
  · exact (isSymm_add_transpose_self R).add (isSymm_diagonal d)

/-- The matrix `d dᵀ` has the diagonal `d`, and a uniform `R + Rᵀ` absorbs the rest of it. -/
theorem randomSymmetric_eq : randomSymmetric ℓ = (unif (Square ℓ)).map symmetrize + outerSquare ℓ := by
  rw [randomSymmetric_eq_add_diagonal, unif_map, outerSquare, law_add_law, law_prod', law_prod']
  refine Law.bind_congr _ fun d => ?_
  obtain ⟨R, hR⟩ := exists_symmetrize_add_diagonal (transpose_vecMulVec d d)
  simp only [vecMulVec_apply, F2.mul_self] at hR
  rw [← law_comp (law_add_right R)]
  simp only [symmetrize_add, add_assoc, hR]

/-! ## The lemma -/

/-- The noise outside the rows and columns `U` is independent of the noise inside them. -/
theorem noiseMatrix_split (U : Finset (Fin ℓ)) : noiseMatrix ℓ τ = (noiseMatrix ℓ τ).bind fun E₀ =>
    (noiseMatrix ℓ τ).map fun E => of fun i j => if i ∈ U ∨ j ∈ U then E₀ i j else E i j := by
  conv_lhs => rw [noiseMatrix, bernoulliBits, Law.iid, ← Law.pi_resample _ fun p : Fin ℓ × Fin ℓ => ¬(p.1 ∈ U ∨ p.2 ∈ U)]
  simp only [ite_not]
  rfl

/-- Lemma 4.3 with the noise in the rows and columns `U` fixed to that of `E₀`. -/
theorem gram_add_noise_given (hard : (lpn k ℓ τ).DecisionHard T ε) (size : S + 2 * ℓ ^ 3 + ℓ * (ℓ * (2 * k + 1)) ≤ T)
    {U : Finset (Fin ℓ)} (few : #U ≤ k) (E₀ : Square ℓ) :
    gram ℓ (10 * k + 1) + ((noiseMatrix ℓ τ).map fun E => symmetrize (of fun i j => if i ∈ U ∨ j ∈ U then E₀ i j else E i j))
      ≈[S, ℓ * ε + 4 / 2 ^ k] randomSymmetric ℓ := by
  have circuit : HasCirc (symmetrize : Square ℓ → _) (2 * ℓ ^ 3) :=
    (ringCirc_F2.matrixAdd (Fintype.card_fin ℓ).le (Fintype.card_fin ℓ).le (IsProj.id.hasCirc (s := 0))
      ((isProj_matrix (f := transpose) fun i j => isProj_entry .id j i).hasCirc (s := 0))).mono (by omega)
  have shifted := indist_add_right (lowRank_add_noise_outside hard size few)
    (.pure (of fun i j => if i ∈ U ∨ j ∈ U then E₀ i j else 0))
  have symmetrized := indist_add_right (shifted.map circuit le_rfl) (outerSquare ℓ)
  rw [unif_add, ← randomSymmetric_eq, add_assoc (lowRank _ _), add_map _ _ symmetrize_add, add_right_comm, ← gram_odd,
    show 2 * (5 * k) = 10 * k by ring] at symmetrized
  refine (congrArg (gram ℓ _ + · ≈[_, _] _) ((noiseMatrix ℓ τ).map_congr fun E => congrArg symmetrize ?_)).mp symmetrized
  exact Matrix.ext fun i j => by by_cases inside : i ∈ U ∨ j ∈ U <;> simp [inside]

/-- **Lemma 4.3.** If LPN is hard, then `Vᵀ V + N` looks like a uniform symmetric matrix, even to a circuit that is told
anything about `k` columns of `N`. -/
theorem gram_add_noise {Z : Type} [Bits Z] (hard : (lpn k ℓ τ).DecisionHard T ε)
    (size : S + 2 * ℓ ^ 3 + ℓ * (ℓ * (2 * k + 1)) ≤ T) {U : Finset (Fin ℓ)} (few : #U ≤ k) (leak : Square ℓ → Z)
    (reads : ∀ N N', (∀ i, ∀ j ∈ U, N i j = N' i j) → leak N = leak N') :
    ((symmetricNoise ℓ τ).bind fun N => (gram ℓ (10 * k + 1)).map fun W => (W + N, leak N))
      ≈[S, ℓ * ε + 4 / 2 ^ k] (symmetricNoise ℓ τ).bind fun N => (randomSymmetric ℓ).map fun A => (A, leak N) := by
  rw [symmetricNoise, noiseMatrix_split U]
  simp only [Law.map_bind, Law.bind_bind]
  refine Indist.bind _ fun E₀ => ?_
  have fixed (E : Square ℓ) :
      leak (symmetrize (of fun i j => if i ∈ U ∨ j ∈ U then E₀ i j else E i j)) = leak (symmetrize E₀) :=
    reads _ _ fun i j hj => by simp [symmetrize_apply, hj]
  have given := (gram_add_noise_given hard size few E₀).map_proj (IsProj.id.prodMk (.const (leak (symmetrize E₀))))
  simp only [fixed, Law.bind_const]
  exact (congrArg (· ≈[_, _] _) ((gram ℓ _).bind_comm (noiseMatrix ℓ τ) fun W E => .pure (W + symmetrize _, _))).mp given

end WorstCaseCodes.Gram
