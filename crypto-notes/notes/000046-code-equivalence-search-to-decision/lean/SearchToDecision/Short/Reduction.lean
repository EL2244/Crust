import SearchToDecision.Statements
import SearchToDecision.Short.ColumnTest
import SearchToDecision.Short.Duality
import SearchToDecision.Short.Subcodes
import SearchToDecision.Solvers.Guessing
import SearchToDecision.Solvers.Repetition

/-!
# The short reduction (Section 5)

The test of a pair of columns works only on average over codes, and we have one code. So we guess the secret on `2t` columns, and
average the test over the subcodes. They are worth about `q^t` independent codes.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

namespace Short
variable {F : Type} [Field F] [Fintype F] [Bits F] {M : Machine F} {n k : ℕ} {s β ε : ℝ}

/-- **Step 1.** A distinguisher gives a test that is sensitive to one column. The hybrid argument stops while `k - b` columns are
still common, which is at least a quarter of them. -/
theorem exists_sensitive_test [Nonempty (Fin n)] [M.Fits (Fin n)] [M.Fits (Fin k)] {D : Input F n k → Bool} (hD : M.Computes D s)
    (gap : ε ≤ advantage D) {b : ℕ} (redundancy : k + b ≤ n) (quarter : n + 4 * b ≤ 4 * k)
    (noticeable : 8 / (card F : ℝ) ^ b ≤ ε) :
    ∃ δ, IsPairTest δ ∧ M.Estimates (fun x : Input F n k => δ x.1 x.2) (s + 6) ∧ ε / (8 * n) ≤ sensitivity δ := by
  have field : (1 : ℝ) ≤ card F := Nat.one_le_cast.2 Fintype.card_pos
  have length : (0 : ℝ) < n := Nat.cast_pos.2 (Classical.arbitrary (Fin n)).pos
  have pos : 0 < ε := lt_of_lt_of_le (by positivity) noticeable
  have error {a c : ℕ} (le : a + b ≤ c) : (card F : ℝ) ^ a / (card F : ℝ) ^ c ≤ ε / 8 :=
    calc _ ≤ (card F : ℝ) ^ a / (card F : ℝ) ^ (a + b) := by gcongr
      _ = 8 / (card F : ℝ) ^ b / 8 := by field
      _ ≤ ε / 8 := by gcongr
  obtain ⟨δ, hδ, cost, separates⟩ := exists_pairTest (by omega) hD
  obtain ⟨common, -, count⟩ := Finset.exists_subset_card_eq (s := (.univ : Finset (Fin n))) (n := k - b) (by simp; omega)
  obtain ⟨W, blurred⟩ := hδ.exists_sensitive commonᶜ (m := k - b) (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have unrelated := hδ.hybrid_le commonᶜ
  rw [compl_compl, count, Fintype.card_fin] at unrelated
  rw [hybrid_empty, Fintype.card_fin] at blurred
  have many : (n / 4 : ℝ) ≤ (k - b : ℕ) := (div_le_iff₀ four_pos).2 (by norm_cast; omega)
  have falls : ε / 2 ≤ 𝔼 Y, δ Y Y - hybrid δ commonᶜ := by linarith [error redundancy, error (show k - b + b ≤ k by omega)]
  refine ⟨_, hδ.blur W, (estimates_blur W cost).mono (by linarith), ?_⟩
  calc ε / (8 * n) = n / 4 * (ε / 2) / n ^ 2 := by field
    _ ≤ n ^ 2 * sensitivity (blur δ W) / n ^ 2 := by grw [many, falls, blurred]
    _ = _ := by field

variable {δ : Matrix (Fin k) (Fin n) F → Matrix (Fin k) (Fin n) F → ℝ}

/-- On the subcodes of `(P Z)`, every test of a pair of columns has nearly its average value. -/
def TypicalSubcodes (δ : Matrix (Fin k) (Fin n) F → Matrix (Fin k) (Fin n) F → ℝ) (β : ℝ) {t : ℕ}
    (P : Matrix (Fin t ⊕ Fin k) (Fin t ⊕ Fin t) F) (Z : Matrix (Fin t ⊕ Fin k) (Fin (n + 1)) F) : Prop :=
  ∀ i j, |subcodeMean (fun Y => columnTest δ i j Y Y) P.toCols₁ P.toCols₂ Z - 𝔼 Y, columnTest δ i j Y Y| < β / 4

omit [Bits F] in
/-- **Step 4.** Nearly every code has typical subcodes, by Chebyshev's inequality and a union bound over the pairs of columns. -/
theorem IsPairTest.pr_typicalSubcodes (hδ : IsPairTest δ) (pos : 0 < β) (t : ℕ) :
    1 - (8 * (n + 1) ^ 2 / ((card F : ℝ) ^ t * β ^ 2) + (card F : ℝ) ^ t / (card F : ℝ) ^ k) ≤
      𝔼 P, ℙ[Z, TypicalSubcodes δ β (t := t) P Z] := by
  suffices 𝔼 P, ℙ[Z, ¬TypicalSubcodes δ β (t := t) P Z] ≤
      8 * (n + 1) ^ 2 / ((card F : ℝ) ^ t * β ^ 2) + (card F : ℝ) ^ t / (card F : ℝ) ^ k by
    simp only [Law.pr_not, Law.ex_sub, Law.ex_const] at this
    exact sub_le_comm.1 this
  refine (Law.ex_le_add_pr _ (c := 8 * (n + 1) ^ 2 / ((card F : ℝ) ^ t * β ^ 2))
    (bad := fun P : Matrix (Fin t ⊕ Fin k) (Fin t ⊕ Fin t) F => P.rank ≠ card (Fin t ⊕ Fin t)) (by positivity)
    (fun _ => Law.pr_le_one ..) fun P full => ?_).trans (add_le_add le_rfl (pr_rank_ne_card_width_le.trans_eq ?_))
  · rw [not_not, Fintype.card_sum, ← fromCols_toCols P] at full
    refine le_trans (Law.pr_mono _ fun Z atypical => ?_)
      (((unif _).pr_exists_le_card_mul_const fun p : Fin (n + 1) × Fin (n + 1) => subcodeMean_deviation (hδ.rowInvariant p.1 p.2)
        (fun _ => ⟨hδ.nonneg _ _, hδ.le_one _ _⟩) full (show 0 < β / 4 by linarith)).trans_eq ?_)
    · simpa only [TypicalSubcodes, not_forall, not_lt, Prod.exists] using atypical
    · simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      field
  · simp only [Fintype.card_sum, Fintype.card_fin, pow_add]
    field_simp

/-- **Steps 2 and 3.** Guess `2t` columns, and run the tests of pairs of columns on random subcodes. -/
theorem IsPairTest.finds_on_subcodes [Nonempty (Fin n)] (hδ : IsPairTest δ)
    (cost : M.Estimates (fun x : Input F n k => δ x.1 x.2) s) (pos : 0 < β) (small : β ≤ 1) (sensitive : β ≤ sensitivity δ)
    (t : ℕ) (room : k + n + 2 * t + 1 ≤ M.width) :
    M.Finds (Fin (k + t)) (Fin (n + 2 * t + 1)) (4800 * (n + 1) ^ 4 / β ^ 2 * (s + 11) + 1)
      (1 / 2 / (card F * (2 * t + (n + 1))) ^ (2 * t)) (𝔼 P, ℙ[Z, TypicalSubcodes δ β (t := t) P Z]) := by
  have : M.Fits (Fin t ⊕ Fin k) := ⟨by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  have : M.Fits ((Fin t ⊕ Fin t) ⊕ Fin (n + 1)) := ⟨by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  let Long := Matrix (Fin t ⊕ Fin k) ((Fin t ⊕ Fin t) ⊕ Fin (n + 1)) F
  let experiment (i j : Fin (n + 1)) (x : Long × Long) : ℝ := 𝔼 Δ : Matrix (Fin t) (Fin t) F,
    if (subcodeEquations Δ x.1).rank = card (Fin t) then columnTest δ i j (subcode Δ x.1) (subcode Δ x.2) else 0
  have input : M.Computes (fun x : Long × Long => x) 0 := .id
  have estimates (i j : Fin (n + 1)) : M.Estimates (experiment i j) (s + 11) := .ex _ fun Δ =>
    (((estimates_columnTest cost i j).comp (((Machine.Computes.subcode Δ).comp input.fst).pair
      ((Machine.Computes.subcode Δ).comp input.snd))).if_independent ((Machine.Computes.subcodeEquations Δ).comp input.fst)).mono
      (by linarith)
  obtain ⟨κ, hκ, decodes⟩ := hδ.exists_decoder pos small sensitive estimates (by linarith [cost.nonneg])
  refine ((Machine.finds_of_guess (p := 1 / 2) hκ (TypicalSubcodes δ β) le_rfl ?_).reindex (by simp [add_comm])
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)).mono le_rfl (by simp [two_mul]) le_rfl
  intro P Z typical g S S' hS hS'
  obtain ⟨P₁, P₂, rfl⟩ : ∃ P₁ P₂, P = fromCols P₁ P₂ := ⟨_, _, (fromCols_toCols P).symm⟩
  refine decodes _ _ fun i j => lt_of_eq_of_lt (congrArg (|· - _|) (Law.ex_congr _ fun Δ => ?_)) (typical i (g.perm j))
  have rank : (S * (P₂ - P₁ * Δ)).rank = (P₂ - P₁ * Δ).rank := rank_unit_mul hS.unit _
  simp only [subcodeEquations_mul, rank, toCols₁_fromCols, toCols₂_fromCols]
  split
  · next full =>
    obtain ⟨Y, R, hR, value, first, second⟩ := subcode_instance Δ full Z g hS hS'
    rw [value _ (hδ.rowInvariant i (g.perm j)), first, second, ← hδ.columnTest_instance i j isUnit_one hR, Matrix.one_mul]
  · next dependent => exact (reduced_of_rank_ne _ dependent Z).symm

/-- **Theorem 2.1**, counted in operations. -/
theorem exists_solver {t : ℕ} {D : Input F n (n / 2) → Bool} (room : 4 * n ^ 2 ≤ M.width) (hD : M.Computes D 1)
    (gap : ε ≤ advantage D) (hn : 3 ≤ n) (ht : t < (n + 1) / 2) (noticeable : 8 / (card F : ℝ) ^ ((n + 1) / 2 / 2) ≤ ε) :
    ∃ A : Input F (n + 2 * t + 1) ((n + 2 * t + 1) / 2) → MonomialMap F (Fin (n + 2 * t + 1)),
      M.Computes A ((2 * card F * n) ^ (2 * t) / ε ^ 2 * (8 ^ 11 * n ^ 7)) ∧ shortSuccess (card F) n t ε ≤ success A := by
  have field : (1 : ℝ) ≤ card F := Nat.one_le_cast.2 Fintype.card_pos
  have length : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have pos : 0 < ε := lt_of_lt_of_le (by positivity) noticeable
  have small : ε ≤ 1 := gap.trans (advantage_le_one D)
  have := Nat.le_self_pow two_ne_zero n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have fits (m : ℕ) (le : m ≤ n) : M.Fits (Fin m) := ⟨by rw [Fintype.card_fin]; omega⟩
  have := fits n le_rfl
  have := fits (n / 2) (by omega)
  have := fits ((n + 1) / 2) (by omega)
  -- Pass to the dual codes, make a test that is sensitive to one column, and run it on subcodes.
  obtain ⟨D', hD', same⟩ := exists_dual_distinguisher (k' := (n + 1) / 2) hD (by omega)
  obtain ⟨δ, hδ, cost, sensitive⟩ := exists_sensitive_test hD' (same ▸ gap) (by omega) (by omega) noticeable
  have finds := hδ.finds_on_subcodes cost (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) sensitive t (by omega)
  have tests : (1 : ℝ) ≤ n ^ 6 / ε ^ 2 := by grw [← length, small]; norm_num
  have guesses : (1 : ℝ) ≤ (card F * (2 * n)) ^ (2 * t) := one_le_pow₀ (by grw [← field, ← length]; norm_num)
  replace finds := finds.mono (s' := 10 ^ 8 * (n ^ 6 / ε ^ 2)) (p' := 1 / 2 / (card F * (2 * n)) ^ (2 * t))
    (calc _ ≤ 4800 * (2 * n) ^ 4 / (ε / (8 * n)) ^ 2 * (1 + 1 + 6 + 11) + 1 := by gcongr; linarith
      _ = 93388800 * (n ^ 6 / ε ^ 2) + 1 := by field
      _ ≤ _ := by linarith)
    (by gcongr; norm_cast; omega) (hδ.pr_typicalSubcodes (by positivity) t)
  rw [show (n + 1) / 2 + t = (n + 2 * t + 1) / 2 by omega] at finds
  -- Repeat and verify. It remains to add up the costs and the three errors.
  have short : n + 2 * t + 1 ≤ 2 * n := by omega
  obtain ⟨A, hA, solves⟩ := finds.solver (J := n) (by omega) (by grw [short, mul_pow]; exact room) (by linarith) (by positivity)
    (by grw [← guesses]; linarith)
  refine ⟨A, hA.mono ?_, le_trans ?_ solves⟩
  · calc _ = (card F * (2 * n)) ^ (2 * t) / ε ^ 2 * (2 * 10 ^ 9 * n ^ 7) := by field_simp
      _ ≤ _ := by rw [mul_left_comm (card F : ℝ), ← mul_assoc 2]; gcongr; norm_num
  · have sampling : 2 * (8 * (n + 1) ^ 2 / ((card F : ℝ) ^ t * (ε / (8 * n)) ^ 2)) ≤ 1024 * (n + 1) ^ 4 / (card F ^ t * ε ^ 2) :=
      calc _ = 1024 * ((n + 1) ^ 2 * n ^ 2) / (card F ^ t * ε ^ 2) := by field
        _ ≤ 1024 * ((n + 1) ^ 2 * (n + 1) ^ 2) / (card F ^ t * ε ^ 2) := by gcongr; linarith
        _ = _ := by rw [← pow_add]
    have dependent : 2 / (card F : ℝ) ^ ((n + 1) / 2 - t) = 2 * ((card F : ℝ) ^ t / (card F : ℝ) ^ ((n + 1) / 2)) := by
      rw [pow_sub₀ _ (by positivity) ht.le]
      field_simp
    have unlucky : Real.exp (-n) ≤ 2 * (n + 1) ^ 2 * Real.exp (-n) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [sq_nonneg (n : ℝ)])
    unfold shortSuccess
    linarith

end Short

end SearchToDecision
