import PlainMinRank.Scheme.ParityChecks
import PlainMinRank.Rules.Affine
import Shared.Complexity.PolyTime.Search.Elimination

/-!
# An encryption under a uniform key is a list of syndromes (Lemma 13.2)

Take an instance of support learning, transpose it, and draw random parity checks of its code. The checks serve as a public key,
and the syndromes of the noisy codewords are an encryption of 0. This is the one reduction of the paper that is not affine: it
solves linear equations.
-/

noncomputable section
namespace PlainMinRank.Scheme
open Complexity Cryptography Matrix

variable {n r K K' v : ℕ}

/-- A public key has the shape of an instance of support learning. -/
abbrev PublicKey (n K v : ℕ) : Type := (Fin K → Mat n n) × (Fin v → Mat n n)

/-- What an eavesdropper sees: a public key, and the two matrices of a ciphertext. -/
abbrev View (n K v : ℕ) : Type := PublicKey n K v × Mat K v × Mat v v

/-- A public key, with an encryption of 0 for the given coins. -/
def encryptZero (key : PublicKey n K v) (coins : (Fin v → Mat n r) × Mat r n) : View n K v :=
  (key, table key.1 fun j => coins.1 j * coins.2, table key.2 fun j => coins.1 j * coins.2)

/-- Checks and syndromes, arranged as a public key and a ciphertext. -/
def arrange (x : (Fin K ⊕ Fin v → Fin n × Fin n → F2) × (Fin v → Fin K ⊕ Fin v → F2)) : View n K v :=
  ((fun k => of fun a b => x.1 (.inl k) (a, b), fun i => of fun a b => x.1 (.inr i) (a, b)),
    of fun k j => x.2 j (.inl k), of fun i j => x.2 j (.inr i))

theorem law_arrange : law (arrange (n := n) (K := K) (v := v)) = unif _ :=
  law_of_surjective (.mk' arrange fun _ _ => rfl) fun ⟨⟨A, B⟩, Z, Y⟩ =>
    ⟨(Sum.elim (fun k c => A k c.1 c.2) fun i c => B i c.1 c.2, fun j => Sum.elim (Z · j) (Y · j)), rfl⟩

/-- Each matrix as a vector, column by column. Since `arrange` reads row by row, the two together transpose. -/
def flatten (A : Fin K → Mat n n) (k : Fin K) : Fin n × Fin n → F2 := (A k).vec

theorem law_flatten : law (flatten (n := n) (K := K)) = unif _ := law_bijective vec_bijective.comp_left

/-- The reduction. It makes the checks by projecting its coins onto the dual code. -/
def dual (x : PublicKey n K' v) (coins : Fin K ⊕ Fin v → Fin n × Fin n → F2) : View n K v :=
  arrange (fun i => kernelProjection (of (flatten x.1)) *ᵥ coins i,
    fun j i => (kernelProjection (of (flatten x.1)) *ᵥ coins i) ⬝ᵥ flatten x.2 j)

theorem law_dual (x : PublicKey n K' v) :
    law (dual (K := K) x) = (checks _ (flatten x.1)).map fun H => arrange (H, fun j i => H i ⬝ᵥ flatten x.2 j) := by
  let A := of (flatten x.1)
  let project : (Fin K ⊕ Fin v → Fin n × Fin n → F2) →+ Fin K ⊕ Fin v → LinearMap.ker A.mulVecLin :=
    .mk' (fun G i => ⟨kernelProjection A *ᵥ G i, by simp [mul_kernelProjection]⟩)
      fun _ _ => funext fun _ => Subtype.ext (mulVec_add _ _ _)
  have onto := law_of_surjective project fun H => ⟨fun i => H i, funext fun i => Subtype.ext (kernelProjection_mulVec A (H i).2)⟩
  exact law_comp onto fun H => arrange (fun i => (H i).1, fun j i => (H i).1 ⬝ᵥ flatten x.2 j)

/-- The checks annihilate the codewords. -/
theorem law_dual_codeword (A : Fin K' → Mat n n) (s : Fin v → Str K') (E : Fin v → Mat n n) :
    law (dual (K := K) (A, fun i => codeword A (s i) + E i)) =
      (checks _ (flatten A)).map fun H => arrange (H, fun j i => H i ⬝ᵥ flatten E j) := by
  refine (law_dual _).trans ((checks _ (flatten A)).map_congr_support fun H hH => ?_)
  obtain ⟨H, rfl⟩ := mem_support_law.1 hH
  have split (j) : flatten (fun i => codeword A (s i) + E i) j = s j ᵥ* of (flatten A) + flatten E j :=
    funext fun c => by simp [flatten, codeword, vecMul, dotProduct, Matrix.sum_apply]
  have zero (i j) : (H i).1 ⬝ᵥ s j ᵥ* of (flatten A) = 0 := by
    rw [dotProduct_comm, ← dotProduct_mulVec, show of (flatten A) *ᵥ (H i).1 = 0 from (H i).2, dotProduct_zero]
  simp only [split, dotProduct_add, zero, zero_add]

/-- The statistical error of the reduction. -/
def dualError (n K K' v : ℕ) : ℝ := 2 * (2 ^ (K + v + K') / 2 ^ (n * n))

theorem dualError_le (room : K + v + K' + n < n ^ 2) : dualError n K K' v ≤ 1 / 2 ^ n := by
  rw [dualError, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ', ← pow_add, ← pow_two]
  exact pow_le_pow_right₀ one_le_two (by omega)

/-- Checks of a uniform code of matrices, with the syndromes of uniform matrices, are nearly uniform. -/
theorem close_flat_checks :
    Close (dualError n K K' v) (((law (flatten (n := n) (K := K'))).bind (checks (Fin K ⊕ Fin v))).bind fun H =>
      (law (flatten (n := n) (K := v))).map fun Y => (H, fun j i => H i ⬝ᵥ Y j)) (unif _) := by
  simpa only [law_flatten, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, dualError, unif_map] using
    close_checks (κ := Fin K') (ι := Fin n × Fin n) (η := Fin K ⊕ Fin v) (J := Fin v)

/-- Uniform matrices are mapped to a nearly uniform key and ciphertext. -/
theorem dual_unif : Close (dualError n K K' v) ((unif (PublicKey n K' v)).bind fun x => law (dual (K := K) x)) (unif _) := by
  have h := (close_flat_checks (n := n) (K := K) (K' := K') (v := v)).map arrange
  rw [unif_map, law_arrange] at h
  convert h using 1
  simp only [law_dual]
  same_law

/-- An instance is mapped to a nearly uniform key, with an encryption of 0. -/
theorem dual_instance : Close (dualError n K K' v) ((supportLearning n n K' r v).bind fun x => law (dual (K := K) x))
    ((unif (PublicKey n K v)).bind fun key => law (encryptZero (r := r) key)) := by
  have transposed : (law fun x : Mat n r × (Fin v → Mat r n) => (fun j => (x.2 j)ᵀ, x.1ᵀ)) = unif _ :=
    law_of_surjective (.mk' (fun x : Mat n r × (Fin v → Mat r n) => (fun j => (x.2 j)ᵀ, x.1ᵀ)) fun _ _ => rfl)
      fun y => ⟨(y.2ᵀ, fun j => (y.1 j)ᵀ), rfl⟩
  have h := ((close_flat_checks (n := n) (K := K) (K' := K') (v := v)).map arrange).bind_left fun x =>
    law (encryptZero (r := r) x.1)
  rw [unif_map, law_arrange] at h
  convert h using 1
  · simp only [supportLearning, Law.bind_eq, Law.pure_eq, Law.bind_bind, Law.pure_bind, law_dual_codeword,
      ← law_comp transposed (encryptZero _)]
    same_law A L R H
    simp only [arrange, encryptZero, table, innerProduct, dotProduct, Fintype.sum_prod_type, flatten, vec, ← transpose_mul,
      transpose_apply, of_apply, Law.ex_const]
  · same_law

end PlainMinRank.Scheme
