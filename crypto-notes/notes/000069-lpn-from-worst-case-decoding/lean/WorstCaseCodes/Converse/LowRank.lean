import Shared.Cryptography.Noise.ManySecrets
import Shared.Cryptography.Noise.UniformMatrices
import Shared.LinearAlgebra.Subspaces
import WorstCaseCodes.Background.Convolution

/-!
# A matrix of low rank plus noise looks uniform

If LPN is hard, then `X Y + E` looks uniform, for thin uniform matrices `X` and `Y` and noise `E`: each row is an instance of
LPN with its own secret. For Lemma 4.3 we need this with no noise in a few rows and columns `U`.

So erase the rows `U`, and add another product `X' Y'`. Almost always the rows `U` of `X'` are independent. Then `X' Y'` can
take any value in those rows, and it hides that anything but the noise was erased. Transpose, and do the same once more.
-/

noncomputable section
namespace WorstCaseCodes.Gram
open Complexity Cryptography Cryptography.Noise Finset Matrix

/-! ## Sums of independent variables -/

section Sums
variable {A Ω Ω' : Type} [AddCommGroup A] [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {μ ν : Law A} {S : ℕ} {ε : ℝ}

theorem law_add_law (f : Ω → A) (g : Ω' → A) : law f + law g = law fun p : Ω × Ω' => f p.1 + g p.2 :=
  (law_prod fun p : Ω × Ω' => f p.1 + g p.2).symm

theorem nsmul_law (t : ℕ) (f : Ω → A) : t • law f = law fun v : Fin t → Ω => ∑ i, f (v i) := by
  rw [nsmul_eq_iid, Law.iid, ← law_pi_eq_pi fun _ => f, law_map]

theorem nsmul_map_of_additive (t : ℕ) (μ : Law A) {f : A → A} (hf : ∀ a b, f (a + b) = f a + f b) :
    (t • μ).map f = t • μ.map f := by
  induction t with
  | zero => simpa only [zero_nsmul, zero_def, Law.map_pure] using congrArg Law.pure (by simpa using hf 0 0 : f 0 = 0)
  | succ t ih => rw [succ_nsmul, succ_nsmul, add_map _ _ hf, ih]

theorem indist_add_right [Bits A] [LinearBits A] (h : μ ≈[S, ε] ν) (χ : Law A) : μ + χ ≈[S, ε] ν + χ := by
  rw [add_comm μ, add_comm ν]
  exact Indist.bind χ fun c => h.map_shift (IsShift.id.const_add c)

/-- Additive maps with the same range take uniform elements to the same distribution. -/
theorem law_eq_of_same_range {G H : Type} [AddGroup G] [AddGroup H] [Finite G] [Finite H] {f : G → A} {g : H → A}
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y) (le : ∀ x, ∃ y, g y = f x)
    (ge : ∀ y, ∃ x, f x = g y) : law f = law g :=
  law_eq_of_range_eq (.mk' f hf) (.mk' g hg) (le_antisymm (fun _ ⟨x, eq⟩ => eq ▸ le x) fun _ ⟨y, eq⟩ => eq ▸ ge y)

end Sums

/-! ## The random matrices -/

abbrev Square (ℓ : ℕ) : Type := Matrix (Fin ℓ) (Fin ℓ) F2

/-- The product `x yᵀ` of two uniform vectors. -/
def rankOne (ℓ : ℕ) : Law (Square ℓ) := law fun p : Str ℓ × Str ℓ => vecMulVec p.1 p.2

/-- The sum of `t` such products. -/
def lowRank (ℓ t : ℕ) : Law (Square ℓ) := t • rankOne ℓ

/-- Noise of rate `τ` in every entry. -/
def noiseMatrix (ℓ : ℕ) (τ : ℝ) : Law (Square ℓ) := (bernoulliBits (Fin ℓ × Fin ℓ) τ).map fun E => of fun i j => E (i, j)

variable {ℓ k t S T : ℕ} {τ ε : ℝ} {U : Finset (Fin ℓ)}

def eraseRows (U : Finset (Fin ℓ)) (A : Matrix (Fin ℓ) (Fin t) F2) : Matrix (Fin ℓ) (Fin t) F2 :=
  of fun i j => if i ∈ U then 0 else A i j

theorem lowRank_eq : lowRank ℓ t = law fun p : Matrix (Fin ℓ) (Fin t) F2 × Matrix (Fin t) (Fin ℓ) F2 => p.1 * p.2 := by
  have regroup : (law fun v : Fin t → Str ℓ × Str ℓ => (of fun i s => (v s).1 i, of fun s j => (v s).2 j)) = unif _ :=
    law_additive (fun _ _ => rfl) fun p => ⟨fun s => (fun i => p.1 i s, p.2 s), rfl⟩
  rw [lowRank, rankOne, nsmul_law, ← law_comp regroup]
  exact law_congr fun v => Matrix.ext fun i j => by simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]

theorem lowRank_transpose : (lowRank ℓ t).map transpose = lowRank ℓ t := by
  rw [lowRank, nsmul_map_of_additive _ _ transpose_add, rankOne, law_map, ← law_equiv (Equiv.prodComm _ _)]
  exact congrArg (t • ·) (law_congr fun p => transpose_vecMulVec p.2 p.1)

/-- LPN with one secret for each row. -/
theorem lowRank_add_noise (hard : (lpn k ℓ τ).DecisionHard T ε) (size : S + ℓ * (ℓ * (2 * k + 1)) ≤ T) :
    lowRank ℓ k + noiseMatrix ℓ τ ≈[S, ℓ * ε] unif _ := by
  have many := (hard.manySecrets (S := S) (J := Fin ℓ) ringCirc_F2 (by simpa using size)).map_proj
    (f := fun p => (of p.2 : Square ℓ)) IsProj.id.snd
  rw [Fintype.card_fin] at many
  refine (congrArg₂ (Indist _ _) (Law.ext' fun φ => ?_) (Law.prod_map_snd _ (unif (Square ℓ)))).mp many
  have transposed : law (transpose : Matrix (Fin ℓ) (Fin k) F2 → _) = unif _ :=
    law_additive transpose_add fun A => ⟨Aᵀ, rfl⟩
  rw [lowRank_eq, law_prod', ← transposed]
  simp only [NoisyEquations.manySamples, lpn, noiseMatrix, bernoulliBits, Law.iid, Law.pi_prod, Law.pi_uncurry, ← unif_pi,
    add_ex, Law.ex_map, Law.ex_bind, Law.ex_prod, ex_law]
  exact Law.ex_congr _ fun A => Law.ex_congr _ fun s => Law.ex_congr _ fun E =>
    congrArg φ (Matrix.ext fun i j => congrArg (· + E i j) (dotProduct_comm (A j) (s i)))

/-! ## Erasing the noise in a few rows -/

theorem eraseRows_add (A A' : Square ℓ) : eraseRows U (A + A') = eraseRows U A + eraseRows U A' :=
  Matrix.ext fun i j => by by_cases hi : i ∈ U <;> simp [eraseRows, hi]

/-- If the rows `U` of `X` are independent, then adding `X Y` hides whether the rows `U` of `A B` were erased. Both sums are
uniform in the same subspace. -/
theorem law_eraseRows_add {s : ℕ} (B : Matrix (Fin t) (Fin ℓ) F2) (X : Matrix (Fin ℓ) (Fin s) F2)
    (independent : ∀ c, (X.submatrix (Subtype.val : U → Fin ℓ) id)ᵀ *ᵥ c = 0 → c = 0) :
    (law fun p : Matrix (Fin ℓ) (Fin t) F2 × Matrix (Fin s) (Fin ℓ) F2 => eraseRows U (p.1 * B) + X * p.2) =
      law fun p : Matrix (Fin ℓ) (Fin t) F2 × Matrix (Fin s) (Fin ℓ) F2 => p.1 * B + X * p.2 := by
  have erase_mul (A : Matrix (Fin ℓ) (Fin t) F2) : eraseRows U (A * B) = eraseRows U A * B :=
    Matrix.ext fun i j => by by_cases hi : i ∈ U <;> simp [eraseRows, Matrix.mul_apply, hi]
  have cancel (A : Matrix (Fin ℓ) (Fin t) F2) :
      ∃ M : Matrix (Fin s) (Fin t) F2, eraseRows U (A - X * M) = A - X * M := by
    choose M hM using fun j => (exists_mulVec_eq_iff (X.submatrix (Subtype.val : U → Fin ℓ) id) fun i => A i j).2
      fun c hc => by rw [independent c (by rwa [mulVec_transpose]), zero_dotProduct]
    refine ⟨of fun a j => M j a, Matrix.ext fun i j => ite_eq_right_iff.2 fun hi => ?_⟩
    exact (sub_eq_zero.2 (congrFun (hM j) ⟨i, hi⟩).symm).symm
  refine law_eq_of_same_range (fun p q => ?_) (fun p q => ?_) (fun (A, Y) => ?_) fun (A, Y) => ?_
  · simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add, eraseRows_add, add_add_add_comm]
  · simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm]
  · exact ⟨(eraseRows U A, Y), congrArg (· + X * Y) (erase_mul A).symm⟩
  · obtain ⟨M, hM⟩ := cancel A
    refine ⟨(A - X * M, M * B + Y), ?_⟩
    dsimp only
    rw [erase_mul, hM, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc, ← add_assoc, sub_add_cancel]

theorem close_eraseRows_add (few : #U ≤ k) (B : Matrix (Fin t) (Fin ℓ) F2) :
    Close (1 / 2 ^ k) ((law fun A : Matrix (Fin ℓ) (Fin t) F2 => eraseRows U (A * B)) + lowRank ℓ (2 * k))
      ((law fun A : Matrix (Fin ℓ) (Fin t) F2 => A * B) + lowRank ℓ (2 * k)) := by
  have first (g : Matrix (Fin ℓ) (Fin t) F2 → Square ℓ) : law g + lowRank ℓ (2 * k) =
      (unif (Matrix (Fin ℓ) (Fin (2 * k)) F2)).bind fun X =>
        law fun p : _ × Matrix (Fin (2 * k)) (Fin ℓ) F2 => g p.1 + X * p.2 := by
    rw [lowRank_eq, law_add_law, law_left_comm, law_prod]
  rw [first, first]
  refine (Close.of_bad _ fun X good => law_eraseRows_add B X (not_not.1 good)).mono ?_
  refine ((pr_unif_comp (law_submatrix Subtype.val_injective Function.injective_id) _).trans_le
    (pr_dependent_rows (ι := U) (κ := Fin (2 * k)) (F := F2))).trans ?_
  calc _ = (2 : ℝ) ^ #U / 2 ^ (2 * k) := by simp
    _ ≤ 2 ^ k / 2 ^ (2 * k) := div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two few) (by positivity)
    _ = 1 / 2 ^ k := by rw [two_mul, pow_add]; field_simp

/-- At the price of a higher rank, the noise can be erased in `k` rows. The result is transposed, ready for a second use. -/
theorem lowRank_add_erased {χ : Law (Square ℓ)} (few : #U ≤ k) (h : lowRank ℓ t + χ ≈[S, ε] unif _) :
    lowRank ℓ (t + 2 * k) + (χ.map fun E => (eraseRows U E)ᵀ) ≈[S, ε + 2 / 2 ^ k] unif _ := by
  have erased := indist_add_right (h.map_proj (f := eraseRows U)
    (isProj_matrix fun i j => .ite (i ∈ U) (.const 0) (isProj_entry .id i j))) (lowRank ℓ (2 * k))
  rw [add_map _ _ eraseRows_add, add_right_comm] at erased
  have product : Close (1 / 2 ^ k) ((lowRank ℓ t).map (eraseRows U) + lowRank ℓ (2 * k)) (lowRank ℓ (t + 2 * k)) := by
    rw [show lowRank ℓ (t + 2 * k) = lowRank ℓ t + lowRank ℓ (2 * k) from add_nsmul .., lowRank_eq (t := t), law_prod']
    exact Close.bind (unif _) fun B => close_eraseRows_add few B
  have uniform : Close (1 / 2 ^ k) ((unif (Square ℓ)).map (eraseRows U) + lowRank ℓ (2 * k)) (unif _) := by
    simpa only [Matrix.mul_one, law_id, unif_add, unif_map] using close_eraseRows_add few (1 : Square ℓ)
  have transposed := (((indist_add_right product.symm.indist _).trans erased).trans uniform.indist).map_proj
    (f := transpose) (isProj_matrix fun i j => isProj_entry .id j i)
  rw [add_map _ _ transpose_add, lowRank_transpose, unif_map, law_additive transpose_add fun A => ⟨Aᵀ, rfl⟩] at transposed
  exact transposed.mono le_rfl (le_of_eq (by ring))

/-- A matrix of rank `5 k` plus noise looks uniform, even with no noise in `k` of the rows and columns. -/
theorem lowRank_add_noise_outside (hard : (lpn k ℓ τ).DecisionHard T ε) (size : S + ℓ * (ℓ * (2 * k + 1)) ≤ T)
    (few : #U ≤ k) :
    lowRank ℓ (5 * k) + ((noiseMatrix ℓ τ).map fun E => of fun i j => if i ∈ U ∨ j ∈ U then 0 else E i j)
      ≈[S, ℓ * ε + 4 / 2 ^ k] unif _ := by
  have both (E : Square ℓ) : (eraseRows U (eraseRows U E)ᵀ)ᵀ = of fun i j => if i ∈ U ∨ j ∈ U then 0 else E i j :=
    Matrix.ext fun i j => by by_cases hj : j ∈ U <;> simp [eraseRows, hj]
  have twice := lowRank_add_erased few (lowRank_add_erased few (lowRank_add_noise hard size))
  simp only [Law.map_map, both, show k + 2 * k + 2 * k = 5 * k by ring] at twice
  exact twice.mono le_rfl (le_of_eq (by ring))

end WorstCaseCodes.Gram
