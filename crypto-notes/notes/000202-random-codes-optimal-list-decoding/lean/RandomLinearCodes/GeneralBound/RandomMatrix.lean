import RandomLinearCodes.Definitions
import Shared.Algebra.Codes.Dual
import Shared.Algebra.Counting.Subspaces
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.Basic

/-!
# A random linear code is the row space of a random matrix of full rank

Every subspace of dimension `k` has the same number of generator matrices, namely its ordered bases.
-/

open Finset Module LinearCode

namespace RandomLinearCodes

/-- A law whose masses are equal throughout an event is uniform once it is conditioned on that event. -/
theorem cond_eq_unif_cond {Ω : Type} [Finite Ω] [Nonempty Ω] {μ : Law Ω} {E : Ω → Prop} (pos : 0 < μ.pr E)
    (flat : ∀ a b, E a → E b → μ.mass a = μ.mass b) : μ.cond E = (unif Ω).cond E := by
  classical
  have := Fintype.ofFinite Ω
  have pos' := pr_unif_pos (μ.exists_of_pr_pos pos)
  refine Law.ext_mass fun a => ?_
  rw [Law.mass_cond pos, Law.mass_cond pos']
  refine if_ctx_congr Iff.rfl (fun ha => ?_) fun _ => rfl
  rw [div_eq_div_iff pos.ne' pos'.ne']
  simp only [Law.pr_eq, Law.ex_eq_sum_mass, mul_sum, mass_unif]
  refine sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rw [flat a b ha hb, mul_left_comm]
  · simp

variable {F : Type} [Field F] [Fintype F] {k n : ℕ}

omit [Fintype F] in
/-- There are subspaces of every dimension up to `n`. -/
theorem exists_dim_eq (hkn : k ≤ n) : ∃ C : LinearCode F (Fin n), C.dim = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (hkn.trans (finrank_fin_fun F).ge)
  exact ⟨_, (finrank_span_eq_card hv).trans (Fintype.card_fin k)⟩

theorem card_generators {C : LinearCode F (Fin n)} (hC : C.dim = k) :
    Nat.card {G : Matrix (Fin k) (Fin n) F // ofGenerator G = C} =
      ∏ i ∈ range k, (Fintype.card F ^ k - Fintype.card F ^ i) := by
  let bases : {G : Matrix (Fin k) (Fin n) F // ofGenerator G = C} ≃ {b : Fin k → C // LinearIndependent F b} :=
    { toFun G := ⟨fun j => ⟨G.1 j, G.2.le (row_mem_ofGenerator G.1 j)⟩, .of_comp C.subtype <|
        linearIndependent_iff_card_eq_finrank_span.2 ((Fintype.card_fin k).trans ((congrArg dim G.2).trans hC).symm)⟩
      invFun b := ⟨.of fun j => b.1 j, Submodule.eq_of_le_of_finrank_eq (ofGenerator_le.2 fun j => (b.1 j).2) <|
        (finrank_span_eq_card (b.2.map' _ C.ker_subtype)).trans ((Fintype.card_fin k).trans hC.symm)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr bases, card_linearIndependent_eq_prod_range, show finrank F C = k from hC]

/-- The row space of a uniform `k × n` matrix, conditioned on rank `k`, is a uniform subspace of dimension `k`. -/
theorem randomLinearCode_eq_rowSpace (hkn : k ≤ n) :
    randomLinearCode F n k = ((unif (Matrix (Fin k) (Fin n) F)).cond fun G => (ofGenerator G).dim = k).map ofGenerator := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_dim_eq (F := F) hkn
  obtain ⟨G₀, rfl, -⟩ := exists_generator C₀ hC₀
  rw [← Law.cond_map _ ofGenerator (·.dim = k)]
  refine (cond_eq_unif_cond (by rw [Law.pr_map]; exact pr_unif_pos ⟨G₀, hC₀⟩) fun C D hC hD => ?_).symm
  simp only [Law.mass, Law.pr_map, pr_unif', card_generators hC, card_generators hD]

/-- So a property holds for a random linear code at least as often as a random matrix has full rank and that property. -/
theorem pr_rowSpace_le (hkn : k ≤ n) (E : LinearCode F (Fin n) → Prop) :
    ((unif (Matrix (Fin k) (Fin n) F)).pr fun G => (ofGenerator G).dim = k ∧ E (ofGenerator G)) ≤
      (randomLinearCode F n k).pr E := by
  rw [randomLinearCode_eq_rowSpace hkn, Law.pr_map, ← Law.pr_mul_pr_cond]
  exact mul_le_of_le_one_left (Law.pr_nonneg _ _) (Law.pr_le_one _ _)

end RandomLinearCodes
