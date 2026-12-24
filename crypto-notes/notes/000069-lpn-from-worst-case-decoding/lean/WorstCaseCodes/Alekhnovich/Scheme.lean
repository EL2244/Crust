import Shared.Cryptography.Basic
import Shared.Cryptography.Noise.LPN
import Shared.LinearAlgebra.GrowthTactic
import WorstCaseCodes.Definitions

/-!
# Alekhnovich's scheme is as secure as LPN

This is Alekhnovich's own argument. The public key looks uniform, by LPN with `k` unknowns. Under a uniform key, an
encryption of 0 is a noisy word of a random code of dimension about `k - 1`, so it looks like an encryption of 1, by LPN
once more. We use LPN with `k / 2` unknowns for the second step, in its syndrome form.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Filter Matrix NoisyEquations Shared

section
variable {k m : ℕ}

/-- The public key as a parity-check matrix. Its rows are the columns of `A`, and `b`. -/
def checksOfKey (key : Equations k m) : Matrix (Fin (k + 1)) (Fin m) F2 :=
  of fun a i => if lt : a.val < k then key.1 i ⟨a.val, lt⟩ else key.2 i

def keyOfChecks (H : Matrix (Fin (k + 1)) (Fin m) F2) : Equations k m :=
  (of fun i a => H a.castSucc i, fun i => H (.last k) i)

theorem checksOfKey_keyOfChecks (H : Matrix (Fin (k + 1)) (Fin m) F2) : checksOfKey (keyOfChecks H) = H := by
  ext a i
  induction a using Fin.lastCases <;> simp [checksOfKey, keyOfChecks]

theorem law_keyOfChecks : law (keyOfChecks (k := k) (m := m)) = unif _ :=
  Noise.law_additive (fun _ _ => rfl) fun key => ⟨checksOfKey key, by ext <;> simp [checksOfKey, keyOfChecks]⟩

/-- A uniform word that is orthogonal to the key is the projection of a uniform word. -/
theorem cond_orthogonal_eq (key : Equations k m) :
    ((unif (Str m)).cond fun y => key.1.vecMul y = 0 ∧ y ⬝ᵥ key.2 = 0) = law (kernelProjection (checksOfKey key) *ᵥ ·) := by
  have orthogonal (y : Str m) : key.1.vecMul y = 0 ∧ y ⬝ᵥ key.2 = 0 ↔ y ∈ LinearCode.ofParityCheck (checksOfKey key) := by
    change _ ↔ checksOfKey key *ᵥ y = 0
    simp [funext_iff, Fin.forall_fin_succ', checksOfKey, mulVec, vecMul, dotProduct, mul_comm]
  simp only [orthogonal]
  generalize checksOfKey key = H
  let project (u : Str m) : LinearCode.ofParityCheck H :=
    ⟨kernelProjection H *ᵥ u, show H *ᵥ _ = 0 by rw [mulVec_mulVec, mul_kernelProjection, zero_mulVec]⟩
  exact (unif_cond_eq_law (· ∈ LinearCode.ofParityCheck H)).trans (law_comp (Noise.law_additive (f := project)
    (fun u v => Subtype.ext (mulVec_add (kernelProjection H) u v))
    fun y => ⟨y, Subtype.ext (kernelProjection_mulVec H y.2)⟩) _).symm

/-- A key, and a random word with the given syndrome under it. -/
def wordOfSyndrome (p : Matrix (Fin (k + 1)) (Fin m) F2 × Str (k + 1)) (u : Str m) : Equations k m × Str m :=
  (keyOfChecks p.1, kernelProjection p.1 *ᵥ u + genInverse p.1 *ᵥ p.2)

/-- A key, and a random codeword of its code with the error `coins.1`. -/
def noisyCodeword (key : Equations k m) (coins : Str m × Str m) : Equations k m × Str m :=
  (key, kernelProjection (checksOfKey key) *ᵥ coins.2 + coins.1)

/-- A noisy codeword shows no more than the syndrome of its error. -/
theorem noisyCodeword_eq (errors : Law (Str m)) :
    ((unif (Equations k m)).bind fun key => (errors.prod (unif _)).map (noisyCodeword key)) =
      ((syndromeDecoding (k + 1) errors).map Prod.fst).bind fun p => (unif _).map (wordOfSyndrome p) := by
  rw [← law_keyOfChecks]
  simp only [syndromeDecoding, Law.prod, law, Law.map_bind, Law.bind_bind, Law.bind_map, Law.map_map]
  refine Law.bind_congr _ fun H => Law.bind_congr _ fun e => ?_
  refine Eq.trans (law_congr fun u => ?_) (law_comp (law_add_right e) _)
  simp only [noisyCodeword, wordOfSyndrome, checksOfKey_keyOfChecks, mulVec_add, add_assoc]
  simp only [kernelProjection, sub_mulVec _ _ e, one_mulVec, mulVec_mulVec, sub_add_cancel]

/-- The syndrome of a uniform word is uniform, unless the checks are linearly dependent. -/
theorem close_syndrome_unif (r : ℕ) : Close (2 ^ r / 2 ^ m) ((syndromeDecoding r (unif (Str m))).map Prod.fst) (unif _) := by
  rw [unif_prod]
  refine (Close.of_bad (unif (Matrix (Fin r) (Fin m) F2)) (f := fun H => law fun e => (H, H *ᵥ e))
    fun H independent => ?_).mono (Noise.pr_dependent_rows.trans_eq (by simp))
  refine law_comp (Noise.law_additive (mulVec_add H) fun y => (exists_mulVec_eq_iff H y).2 fun s zero => ?_) _
  rw [not_not.1 independent s (by rwa [mulVec_transpose]), zero_dotProduct]

/-- Both kinds of ciphertext are noisy codewords. For the bit 1 the noise is uniform. -/
theorem view_alekhnovichScheme (errors : Law (Str (2 * k))) (bit : F2) :
    ((alekhnovichScheme k errors).view fun _ => bit) = (sample ⟨unif _, unif (Str k), errors⟩).bind fun key =>
      ((if bit = 1 then unif _ else errors).prod (unif _)).map (noisyCodeword key) := by
  refine (sample ⟨unif _, unif (Str k), errors⟩).bind_congr
    (f := fun key => ((alekhnovichScheme k errors).enc key bit).map (key, ·)) fun key => Law.ext' fun φ => ?_
  simp only [alekhnovichScheme, cond_orthogonal_eq, Law.ex_map, Law.ex_prod', noisyCodeword]
  split_ifs
  · simp only [fun y : Str (2 * k) => ex_unif_comp (law_add_left y) fun word => φ (key, word), Law.ex_const]
  · rfl

end

variable {errors : ∀ k, Law (Str (2 * k))}

theorem syndromes_indistinguishable (hard : Polynomially fun k => DecisionHard ⟨unif _, unif (Str (k / 2)), errors k⟩) :
    Indistinguishable (fun k => (syndromeDecoding (k + 1) (errors k)).map Prod.fst)
      fun k => (syndromeDecoding (k + 1) (unif (Str (2 * k)))).map Prod.fst := by
  have small : Polynomially fun k _ ε => 3 / 2 ^ (k / 8) ≤ ε := fun c => by unfold AtSize; growth
  have dependent : Polynomially fun k _ ε => 2 ^ (k + 1) / 2 ^ (2 * k) ≤ ε :=
    Level.error_mul (Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)) (.const 2)
      (.of_forall fun k => le_of_eq (by rw [pow_mul', pow_succ]; push_cast; field_simp))
  refine .trans (ν := fun _ => unif _) ?_ (.symm (.of_close dependent (.of_forall fun _ => close_syndrome_unif _)))
  refine Level.of_reduces (Level.and hard small (by monotonic) (by monotonic))
    (.linear (t := fun k => 4 * (2 * k) ^ 3 + 32 * (2 * k) ^ 5) (by monotonic) (monotonic_indist _ _) (.const 1)
      (by fun_prop) (.const 2) ?_)
  filter_upwards [eventually_ge_atTop 4] with k large S ε _ both
  exact Indist.mono (syndrome_pseudorandom (g := k / 8) (S := S) both.1 (by omega) (by omega)) le_rfl
    (by push_cast; linarith [both.2])

theorem polySize_noisyCodeword (coins : ∀ k, Str (2 * k) × Str (2 * k)) :
    PolySize fun k (key : Equations k (2 * k)) => noisyCodeword key (coins k) :=
  Efficient.polySize_fix (f := fun k coins (key : Equations k (2 * k)) => noisyCodeword key coins)
    (by unfold Efficient Function.uncurry; polytime) coins

theorem polySize_wordOfSyndrome (u : ∀ k, Str (2 * k)) : PolySize fun k p => wordOfSyndrome (k := k) p (u k) :=
  Efficient.polySize_fix (f := fun k (u : Str (2 * k)) p => wordOfSyndrome (k := k) p u)
    (by unfold Efficient Function.uncurry; polytime) u

/-- **Alekhnovich's theorem.** The scheme hides its bit if LPN with its errors is hard for `k` and for `k / 2` unknowns. -/
theorem alekhnovichScheme_hides (keys : Polynomially fun k => DecisionHard ⟨unif _, unif (Str k), errors k⟩)
    (words : Polynomially fun k => DecisionHard ⟨unif _, unif (Str (k / 2)), errors k⟩) :
    Polynomially fun k => (alekhnovichScheme k (errors k)).Hides := by
  have pseudorandom : Indistinguishable (fun k => sample ⟨unif _, unif (Str k), errors k⟩) fun _ => unif _ :=
    .trans (ν := fun _ => (unif _).prod (unif _)) keys (.of_eq fun _ => unif_prod_unif)
  have uniform_key (bit : F2) := pseudorandom.bind_map (fun k => (if bit = 1 then unif _ else errors k).prod (unif _))
    (f := fun _ => noisyCodeword) polySize_noisyCodeword
  simp only [← view_alekhnovichScheme, noisyCodeword_eq] at uniform_key
  have zero := uniform_key 0
  have one := uniform_key 1
  simp only [zero_ne_one, ite_true, ite_false] at zero one
  have middle := (syndromes_indistinguishable words).bind_map (fun k => unif (Str (2 * k))) (f := fun _ => wordOfSyndrome)
    polySize_wordOfSyndrome
  refine Level.imp (L := Polynomially) (zero.trans (middle.trans one.symm)) (monotonic_indist _ _)
    (.of_forall fun k S ε alike b b' => ?_)
  rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one b' with rfl | rfl
  exacts [(Indist.refl _).mono le_rfl alike.nonneg, alike, alike.symm, (Indist.refl _).mono le_rfl alike.nonneg]

end WorstCaseCodes
