import Nechiporuk.Permanent.Select
import Nechiporuk.RankBound

/-!
# A small block counts for more (9.2)

Let a function of `d` bits be a projection of the `k × k` permanent. The block is the set of the `2d` places of the
literals. We can move it about by permuting rows and columns. The paper takes random permutations, and here we add up the
rank bound over the `k²` cyclic shifts. Each entry of the matrix lies in at most `2d` of these blocks.
-/

noncomputable section

namespace Nechiporuk.Permanent

open Finset MvPolynomial Real

variable {ι K V W R J S : Type} [Field K] [CommRing R] [Algebra K R] {A : (ι → Bool) → Matrix V V R} {row col : ι × Bool → V}
  {F : (ι → Bool) → R} {k : ℕ}

theorem HasLiteralsAt.permute (h : HasLiteralsAt A row col) (σ τ : W ≃ V) :
    HasLiteralsAt (fun y => (A y).submatrix σ τ) (fun l => σ.symm (row l)) fun l => τ.symm (col l) where
  literal y l := by simpa using h.literal y l
  constant y y' i j elsewhere := h.constant y y' _ _ fun l => by simpa [Equiv.symm_apply_eq] using elsewhere l

theorem HasLiteralsAt.pad (h : HasLiteralsAt A row col) (B : Matrix W W R) :
    HasLiteralsAt (fun y => .fromBlocks (A y) 0 0 B) (fun l => .inl (row l)) fun l => .inl (col l) where
  literal := h.literal
  constant y y' := by
    rintro (i | i) (j | j) elsewhere <;> try rfl
    exact h.constant y y' i j fun l => by simpa using elsewhere l

/-- A direct sum with an identity matrix makes the order exactly `k`. -/
theorem IsProjection.exists_matrix (h : IsProjection F k) :
    ∃ (A : (ι → Bool) → Matrix (Fin k) (Fin k) R) (row col : _), HasLiteralsAt A row col ∧ ∀ y, (A y).permanent = F y := by
  obtain ⟨V, _, _, A, row, col, order, literals, value⟩ := h
  have σ : Fin k ≃ V ⊕ Fin (k - Fintype.card V) := Fintype.equivOfCardEq (by simp; omega)
  exact ⟨_, _, _, (literals.pad 1).permute σ σ, fun y => by simp [permanent_fromBlocks, value]⟩

theorem aeval_permanent (z : Fin k × Fin k → R) :
    aeval z (genericMatrix K k).permanent = (Matrix.of fun i j => z (i, j)).permanent := by
  simp [Matrix.permanent]

variable [Fintype J] [Fintype S] {P : AlgebraicProgram K (Fin k × Fin k)} {y : S → J → ι → Bool}

/-- The rank bound, for the block that consists of the places of the literals. -/
theorem HasLiteralsAt.le_occurrencesIn {A : (ι → Bool) → Matrix (Fin k) (Fin k) R} {row col : ι × Bool → Fin k}
    (h : HasLiteralsAt A row col) (computes : P.polynomial = (genericMatrix K k).permanent)
    (independent : LinearIndependent K fun s => ∏ j, (A (y s j)).permanent) :
    edgesNeeded (logb 2 (Fintype.card S)) (Fintype.card J) ≤ P.occurrencesIn (Set.range fun l => (row l, col l)) := by
  set Y := Set.range fun l => (row l, col l)
  let z (e : Fin k × Fin k) := A (fun _ => false) e.1 e.2
  have (y : ι → Bool) (e : Fin k × Fin k) : ∃ a : K, combine Y z (fun _ => algebraMap K R a) e = A y e.1 e.2 := by
    by_cases inside : e ∈ Y
    · simp only [combine_of_mem inside]
      obtain ⟨l, rfl⟩ := inside
      exact ⟨if y l.1 = l.2 then 1 else 0, by rw [h.literal]; split_ifs <;> simp⟩
    · exact ⟨0, (combine_of_notMem inside).trans (h.constant _ _ _ _ fun l hi hj => inside ⟨l, Prod.ext hi hj⟩)⟩
  choose point entries using this
  refine P.le_occurrencesIn Y z (fun s => Submodule.subset_span ⟨fun j => point (y s j), ?_⟩) independent
  refine prod_congr rfl fun j _ => ?_
  rw [computes, aeval_permanent]
  exact congrArg _ (Matrix.ext fun a b => entries (y s j) (a, b))

/-- **(9.2) and Lemma 9.4.** Independent products of values of a projection bound the number of occurrences in any program
for the permanent. -/
theorem IsProjection.le_occurrences [Fintype ι] [NeZero k] (h : IsProjection F k)
    (computes : P.polynomial = (genericMatrix K k).permanent) (independent : LinearIndependent K fun s => ∏ j, F (y s j)) :
    k ^ 2 * edgesNeeded (logb 2 (Fintype.card S)) (Fintype.card J) ≤ 2 * Fintype.card ι * P.occurrences := by
  obtain ⟨A, row, col, literals, value⟩ := h.exists_matrix
  let Y (shift : Fin k × Fin k) := Set.range fun l => (row l, col l) + shift
  have each (shift : Fin k × Fin k) : edgesNeeded (logb 2 (Fintype.card S)) (Fintype.card J) ≤ P.occurrencesIn (Y shift) :=
    (literals.permute (Equiv.addRight shift.1).symm (Equiv.addRight shift.2).symm).le_occurrencesIn (y := y) computes
      (by simpa only [Matrix.permanent_submatrix_equiv, value] using independent)
  have total := P.sum_occurrencesIn_le Y (c := 2 * Fintype.card ι) fun e =>
    calc _ ≤ #(univ.image fun l => e - (row l, col l)) := card_le_card fun shift h => by
            obtain ⟨l, rfl⟩ : e ∈ Y shift := by simpa using h
            exact mem_image.2 ⟨l, mem_univ l, add_sub_cancel_left _ _⟩
      _ ≤ _ := card_image_le.trans (by simp [mul_comm])
  calc _ = ∑ _shift : Fin k × Fin k, edgesNeeded (logb 2 (Fintype.card S)) (Fintype.card J) := by simp [sq]
    _ ≤ ∑ shift, (P.occurrencesIn (Y shift) : ℝ) := sum_le_sum fun shift _ => each shift
    _ ≤ _ := by exact_mod_cast total

end Nechiporuk.Permanent
