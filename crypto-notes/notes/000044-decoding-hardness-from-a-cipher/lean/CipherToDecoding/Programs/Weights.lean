import Shared.Algebra.Hamming
import Shared.Complexity.Circuit.Boolean

/-!
# Weights of sums and tensor products

The vectors of the reduction are long, and are built from sparse vectors in ways that keep them sparse.
-/

namespace CipherToDecoding.Weight
open Complexity

variable {I J : Type} [Fintype I] [Fintype J] {w : ℕ}

theorem sum_type (x : I ⊕ J → F2) :
    hammingNorm x = (hammingNorm fun i => x (.inl i)) + hammingNorm fun j => x (.inr j) := by
  simp only [hammingNorm_eq_sum, Fintype.sum_sum_type]

theorem sum_mul_le {J : I → Type} [∀ i, Fintype (J i)] (a : I → F2) {b : ∀ i, J i → F2}
    (h : ∀ i, hammingNorm (b i) ≤ w) : ∑ i, (hammingNorm fun j => a i * b i j) ≤ hammingNorm a * w := by
  rw [hammingNorm_eq_sum a, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases F2.eq_zero_or_one (a i) with e | e
  · simp [e, hammingNorm]
  · simpa [e] using h i

theorem sigma_le {J : I → Type} [∀ i, Fintype (J i)] (a : I → F2) {b : ∀ i, J i → F2}
    (h : ∀ i, hammingNorm (b i) ≤ w) : (hammingNorm fun p : Σ i, J i => a p.1 * b p.1 p.2) ≤ hammingNorm a * w :=
  le_trans (by simp only [hammingNorm_eq_sum, Fintype.sum_sigma, le_refl]) (sum_mul_le a h)

/-- Weights multiply in a tensor product, even if the second factor depends on the coordinate of the first. -/
theorem tensor_le {v : ℕ} {a : I → F2} {b : I → J → F2} (ha : hammingNorm a ≤ v) (hb : ∀ i, hammingNorm (b i) ≤ w) :
    (hammingNorm fun p : I × J => a p.1 * b p.1 p.2) ≤ v * w :=
  le_trans (by simp only [hammingNorm_eq_sum, Fintype.sum_prod_type, le_refl])
    ((sum_mul_le a hb).trans (Nat.mul_le_mul_right _ ha))

theorem sum_le {I : Type} (S : Finset I) (b : I → J → F2) :
    hammingNorm (∑ i ∈ S, b i) ≤ ∑ i ∈ S, hammingNorm (b i) :=
  Finset.le_sum_of_subadditive (fun x : J → F2 => hammingNorm x) (by simp) (fun x y => hammingNorm_add_le x y) S b

/-- A sparse combination of sparse vectors is sparse. -/
theorem combination_le {v : ℕ} {a : I → F2} {b : I → J → F2} (ha : hammingNorm a ≤ v)
    (hb : ∀ i, hammingNorm (b i) ≤ w) : hammingNorm (∑ i, a i • b i) ≤ v * w :=
  (sum_le _ _).trans ((sum_mul_le a hb).trans (Nat.mul_le_mul_right _ ha))

theorem single_le [DecidableEq I] (i : I) (c : F2) : hammingNorm (Pi.single i c : I → F2) ≤ 1 :=
  hammingNorm_le_card (s := {i}) fun _ h => Pi.single_eq_of_ne (by simpa using h) _

theorem unit_or_zero_le [DecidableEq I] : ∀ i : Option I, hammingNorm (i.elim (0 : I → F2) (Pi.single · 1)) ≤ 1
  | none => hammingNorm_zero.trans_le zero_le_one
  | some i => single_le i 1

/-- A vector of weight at most `W` is a sum of `W` vectors, each a unit vector or zero. -/
theorem exists_sum_of_units [DecidableEq I] {W : ℕ} {v : I → F2} (h : hammingNorm v ≤ W) :
    ∃ place : Fin W → Option I, ∑ w, (place w).elim (0 : I → F2) (Pi.single · 1) = v := by
  induction W generalizing v with
  | zero => exact ⟨Fin.elim0, by simpa using (hammingNorm_eq_zero.1 (Nat.le_zero.1 h)).symm⟩
  | succ W ih =>
    by_cases zero : v = 0
    · exact ⟨fun _ => none, by simp [zero]⟩
    obtain ⟨f, hf⟩ := Function.ne_iff.1 zero
    have lighter : hammingNorm (Function.update v f 0) ≤ hammingNorm v - 1 := by
      refine (hammingNorm_le_card (s := ({i | v i ≠ 0} : Finset I).erase f) fun i hi => ?_).trans
        (Finset.card_erase_of_mem (by simpa using hf)).le
      by_cases e : i = f
      · simp [e]
      · simpa [e] using hi
    obtain ⟨place, sum⟩ := ih (v := Function.update v f 0) (by omega)
    refine ⟨Fin.cons (some f) place, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum]
    funext i
    by_cases e : i = f <;> simp [e, F2.eq_one_of_ne_zero hf]

end CipherToDecoding.Weight
