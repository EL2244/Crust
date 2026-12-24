import IndependentWeights
import PolyMultipliers.ClosedInstances
/-! The product form and the clause on subsets at the sizes of shape 2, with no open hypothesis. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace ShortAgreementSets.Subsets
abbrev B0 : Type := GaloisField 2 64
abbrev F0 : Type := FiniteField.Extension B0 2 3
noncomputable instance : Fintype B0 := .ofFinite _
noncomputable instance : Fintype F0 := .ofFinite _
lemma card_B0 : Fintype.card B0 = 2 ^ 64 := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 64 (by norm_num))
lemma rank_F0 : finrank B0 F0 = 3 := FiniteField.finrank_extension _ _ _
noncomputable def v : Basis (Fin 3) B0 F0 := finBasisOfFinrankEq B0 F0 rank_F0
noncomputable def e : Fin 24 × Unit ≃ (Fin 3 → Bool) × Fin 3 := Fintype.equivOfCardEq (by simp)
/-- σ = X^8 -/
noncomputable def σ : Split B0 B0 (Fin 3 → Bool) 8 := ⟨X ^ 8, monic_X_pow 8, natDegree_X_pow 8, by norm_num,
  (degreeLT.basis B0 8).reindex (Fintype.equivOfCardEq (by simp))⟩
/-- the elements outside the small field -/
noncomputable def Z : Finset F0 := {ζ | ζ ∉ Set.range (algebraMap B0 F0)}
lemma card_Z : #Z = 2 ^ 192 - 2 ^ 64 := by
  rw [show Z = univ \ univ.image (algebraMap B0 F0) by ext; simp [Z], card_univ_sdiff,
    card_image_of_injective _ (algebraMap B0 F0).injective, card_univ, Module.card_eq_pow_finrank (K := B0), card_B0,
    rank_F0, ← pow_mul]
/-- three row folds or three column folds, each with `a` bad values beside the one of a fixed array -/
noncomputable def lab (a : ℕ) : ℝ≥0 := 0 + (1 : ℕ) * (1 : ℕ) / #(univ : Finset F0) + a * (1 : ℕ) / #(univ : Finset F0)
noncomputable def rows (a : ℕ) := sc Unit (lab a) 3 (fun i => v (e i).2) fun i => (e i).1
noncomputable def cols (a : ℕ) := sc Unit (lab a) 3 (1 : (Fin 3 → Bool) → F0) id
lemma lab0 : lab 0 = 0 + (1 : ℕ) * (1 : ℕ) / #(univ : Finset F0) := by simp [lab]
lemma lab_add (a : ℕ) : lab 0 + a * (1 : ℕ) / #(univ : Finset F0) = lab a := by rw [lab0, lab]
lemma cols_fold (a : ℕ) : FoldsAfter F0 a id (cols 0) (cols a) :=
  .start eqP_indep' (by
    have := folds_eq (F := F0) Unit (lab 0) a 3 1 id
    simp only [Pi.one_apply, map_one, one_mul, id, lab_add] at this
    exact this)

/-- The product form with Θ = 279, r' = 45 and 2^44 - 1 bad values of ζ among 2^192 - 2^64. -/
theorem form_small (Dom : Finset B0) : Form (Dom := Dom) σ (fun (_ : Unit) _ => cols 0) (fun _ _ => cols (2 ^ 52))
    (id : _ → Fin 24 × Unit → F0) id Z 25 279 (2 ^ 44 - 1) 45 (2 * 8)
    (fun o ζ p => ∑ u, o u * aeval ζ (σ.cmp p u)) (fun o ζ i => aeval σ.sg (rep B0 ζ (o.1 i))) 1 :=
  form_product σ (by norm_num) (fun _ _ => cols_fold _) rank_F0
    (fun _ h => generator_of_prime (rank_F0.symm ▸ Nat.prime_three) (mem_filter.1 h).2)
    (by simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
    (by simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel) (by norm_num) (by norm_num)

/-- `subsets` on 34816 points, with power seeds and 17 independent points, for the relation "the array is f₀". -/
theorem subsets_small : ∃ Dom : Finset B0, #Dom = 34816 ∧
    ∀ (f₀ : Table B0 ((Fin 24 × Unit) × (Fin 3 → Bool)) 25) (pr : Projection B0 25),
    (commit (Dom := Dom) Set.univ (1 / 2 ^ 137) (fun (χ : Fin (37 + 1) → B0 × B0) (_ : Fin 1) (i : Fin 24) =>
        ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * X ^ (j : ℕ)) (8 * 25 + 37) fun _ (_ : Unit) =>
      second (seq (rows 325) fun _ => cols (2 ^ 52))
        (fun o => {fold (fun j => o.1 j.1 * o.2 j.2) fun j => (f₀ j : B0[X])}) 25 ((2 ^ 44 - 1 : ℕ) / #Z) Z (8 * 25 + 2 * 8)
        (fun o ζ p => ∑ u, o.2 u * aeval ζ (σ.cmp p u)) fun o ζ i => aeval σ.sg (rep B0 ζ (o.1 i))).RBR
      fun p => ∀ 𝒜 : Finset Dom, (1 / 2 ^ 118 : ℝ≥0) <
          Pr (fun q : Fin 17 → Dom => p.accepts (Set.range q) ∧ Set.range q ⊆ 𝒜) →
        (∃ D P, Frac (8 * 25) 37 (Pass p ∩ 𝒜) (fun i : Fin 24 × Unit => p.U i.1 i.2) D P) ∧
        ∀ D P, Frac (8 * 25) 37 (Pass p ∩ 𝒜) (fun i : Fin 24 × Unit => p.U i.1 i.2) D P →
          (fun j => pr.pr (σ.cmpRat (rat (P j.1) / rat D) j.2)) = f₀ := by
  obtain ⟨Dom, -, hn⟩ := exists_subset_card_eq (s := (univ : Finset B0)) (n := 34816) (by rw [card_univ, card_B0]; norm_num)
  refine ⟨Dom, hn, fun f₀ pr => subsets (As := 326) (a := 2 ^ 52) (π₁ := fun _ => rows 0) (Rel := fun _ => (· = f₀)) σ pr
    (by norm_num) (first_powers (by norm_num) (by norm_num) (isBasis_graded degree_X_pow _) (by norm_num) (by norm_num) ?_)
    (fun _ => by simpa only [rows, cols, lab0, id] using Weights.s1 e v f₀)
    (fun _ => .start ((eqP_indep v.linearIndependent).comp e e.injective)
      (by rw [rows, rows, ← lab_add 325]; exact folds_eq Unit _ 325 3 _ _))
    (fun _ _ => cols_fold _) (fun T hT => (lastRound_independent 17 _ T hT).trans (by rw [hn]; norm_num))
    (by norm_num) rfl (by norm_num) (form_small Dom) (by norm_num) (by norm_num) (by norm_num)⟩
  rw [hn, card_B0]
  simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
#print axioms card_Z
#print axioms form_small
#print axioms subsets_small
end ShortAgreementSets.Subsets
