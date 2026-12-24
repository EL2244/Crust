import OneHardCode.Rules.Hiding
import Shared.Algebra.Hamming
import Shared.Cryptography.Definitions.Attackers

/-!
# Masks

Syndromes are used as one-time pads: any string can be published under a mask that is the sum of a few public strings. A matrix is
the list of its columns here, so that a syndrome is a `codeword`.
-/

noncomputable section
namespace OneHardCode
open Complexity Cryptography Filter

/-- Any `r` bits can be hidden as a public string plus at most `w` of `n` public strings. -/
def Masks (n r w : ℕ) (ε : ℝ) : Prop :=
  Hides ε fun (x : Str r) (p : (Fin n → Str r) × Str r) => ∃ e, hammingNorm e ≤ w ∧ x = p.2 + codeword p.1 e

/-- All that Step 1 and the long codes need from the given code. For `k` bits of security, `O(k)` public strings mask `2 ^ B` bits,
where `2 ^ B` lies between `k ^ (1 + 1 / C)` and `k ^ C`. Their choice may depend on the public strings in any way. -/
def MaskFamily (C : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ B, k ^ (C + 1) ≤ (2 ^ B) ^ C ∧ 2 ^ B ≤ k ^ C ∧ Masks (2 ^ (2 * B)) (2 ^ B) (C * k) (1 / 2 ^ k)

variable {n r w : ℕ} {ε : ℝ}

/-- A sparse vector is given by a list of positions, some of which are unused. -/
theorem exists_positions {ι : Type} [Fintype ι] {e : ι → F2} (h : hammingNorm e ≤ w) :
    ∃ σ : Fin w → Option ι, ∀ (V : Type) [AddCommGroup V] [Module F2 V] (G : ι → V), codeword G e = ∑ i, (σ i).elim 0 G := by
  classical
  have list (w : ℕ) : ∀ S : Finset ι, S.card ≤ w → ∃ σ : Fin w → Option ι,
      ∀ (V : Type) [AddCommGroup V] (G : ι → V), ∑ i ∈ S, G i = ∑ i, (σ i).elim 0 G := by
    induction w with
    | zero => exact fun S h => ⟨fun _ => none, by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 h)]⟩
    | succ w ih =>
      intro S h
      rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨fun _ => none, by simp⟩
      obtain ⟨σ, hσ⟩ := ih (S.erase a) (by rw [Finset.card_erase_of_mem ha]; omega)
      exact ⟨Fin.cons (some a) σ, fun V _ G => by
        rw [← Finset.add_sum_erase S G ha, hσ, Fin.sum_univ_succ]; rfl⟩
  obtain ⟨σ, hσ⟩ := list w (Finset.univ.filter fun i => e i = 1)
    ((Finset.card_le_card fun i hi => by simp_all).trans h)
  exact ⟨σ, fun V _ _ G => (F2.sum_smul_eq _ _ _).trans (hσ V G)⟩

variable (V : Type) [AddCommGroup V] [Module F2 V] [Finite V]

/-- Masking an element of any space of dimension at most `r`. -/
theorem Masks.hides (h : Masks n r w ε) (fits : dim V ≤ r) :
    Hides ε fun (x : V) (p : (Fin n → V) × V) => ∃ e, hammingNorm e ≤ w ∧ x = p.2 + codeword p.1 e := by
  let φ : Str r →+ V := .mk' (fun y => (coords V).symm fun i => y (i.castLE fits)) fun _ _ => (coords V).symm.map_add _ _
  refine Hides.map h (fun x j => if h : j.1 < dim V then coords V x ⟨j, h⟩ else 0) (fun p => (fun i => φ (p.1 i), φ p.2))
    fun x p ⟨e, sparse, eq⟩ => ⟨e, sparse, ?_⟩
  rw [← map_codeword, ← map_add, ← eq]
  simp [φ]

/-- The same, with the error written as `w` column indices in any alphabet that is large enough. -/
theorem Masks.columns (h : Masks n r w ε) (fits : dim V ≤ r) (A : Type) [Fintype A] (large : n < Fintype.card A) :
    Hides ε fun (x : V) (p : (A → V) × V) => ∃ σ : Fin w → A, x = p.2 + ∑ i, p.1 (σ i) := by
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le (α := Option (Fin n)) (β := A) (by simpa using large)
  obtain ⟨read, inverse⟩ := name.injective.hasLeftInverse
  have pad (o : Option (Fin n)) : Affine fun p : (Fin n → V) × V => o.elim 0 p.1 := by cases o <;> simp only [Option.elim] <;> affine
  refine (h.hides V fits).map id (fun p => (fun a => (read a).elim 0 p.1, p.2)) fun x p ⟨e, sparse, eq⟩ => ?_
  obtain ⟨σ, hσ⟩ := exists_positions sparse
  exact ⟨fun i => name (σ i), by simpa only [inverse _, hσ, id] using eq⟩

end OneHardCode
