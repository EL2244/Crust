import SearchToDecision.Invariants.Basic
import SearchToDecision.Short.ColumnTest
import SearchToDecision.Solvers.Basic

/-!
# A distinguisher gives a solver or an invariant (Lemma 7.2)

If the tests of pairs of columns work equally well on all codes, they work on ours. If they do not, then how well they work is an
invariant that varies. We use the tests of the short reduction as they are, where the paper has one for each triple of columns.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix Short
open Fintype (card)

section
variable {F : Type} [Field F] [Fintype F] [Bits F] {M : Machine F} {n k : ℕ} [Nonempty (Fin n)] {s β : ℝ}
  {δ : Matrix (Fin k) (Fin n) F → Matrix (Fin k) (Fin n) F → ℝ}

omit [Nonempty (Fin n)] in
/-- How well the test of a pair of columns works is an invariant. -/
theorem Short.IsPairTest.invariant (hδ : IsPairTest δ) (cost : M.Estimates (fun x : Input F n k => δ x.1 x.2) s)
    (i j : Fin (n + 1)) :
    M.Invariant (fun Y => columnTest δ i j Y Y) {i, j} s :=
  ⟨((estimates_columnTest cost i j).comp (Machine.Computes.id.pair .id)).mono (by linarith), hδ.rowInvariant i j, hδ.marked i j⟩

/-- If none of these invariants varies much, then by Chebyshev's inequality the tests find the permutation for most codes. -/
theorem Short.IsPairTest.finds_of_variance_le (hδ : IsPairTest δ) (cost : M.Estimates (fun x : Input F n k => δ x.1 x.2) s)
    (hs : 1 ≤ s) (pos : 0 < β) (small : β ≤ 1) (sensitive : β ≤ sensitivity δ) {v : ℝ}
    (flat : ∀ i j, Var (fun Y => columnTest δ i j Y Y) ≤ v) :
    M.Finds (Fin k) (Fin (n + 1)) (4800 * (n + 1) ^ 4 / β ^ 2 * s) (1 / 2) (1 - (n + 1) ^ 2 * (v / (β / 4) ^ 2)) := by
  obtain ⟨κ, hκ, decodes⟩ := hδ.exists_decoder pos small sensitive (estimates_columnTest cost) hs
  have rare := (unif _).pr_exists_le_card_mul_const fun p : Fin (n + 1) × Fin (n + 1) =>
    ((unif _).chebyshev (X := fun Y => columnTest δ p.1 p.2 Y Y) (t := β / 4) (by linarith)).trans
      (div_le_div_of_nonneg_right (flat p.1 p.2) (sq_nonneg _))
  rw [Fintype.card_prod, Fintype.card_fin, ← pow_two, Nat.cast_pow, Nat.cast_succ] at rare
  refine ⟨κ, hκ, (sub_le_sub_left rare 1).trans ?_⟩
  rw [← Law.pr_not]
  refine Law.pr_mono _ fun Y typical g S S' hS hS' => decodes _ _ fun i j => ?_
  simp only [hδ.columnTest_instance i j hS hS']
  exact not_le.1 fun far => typical ⟨(i, g.perm j), far⟩

end

/-- **Lemma 7.2 (hybrid).** -/
theorem solver_or_invariant : ∃ c : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Bits F] (M : Machine F) (n k : ℕ)
    (D : Input F n k → Bool) (ε : ℝ), 2 ≤ n → 100 * n ^ 2 ≤ M.width → M.Computes D 1 →
    8 * (card F : ℝ) ^ k / (card F : ℝ) ^ n ≤ ε → ε ≤ advantage D →
      M.Finds (Fin k) (Fin (n + 1)) ((n / ε) ^ c) (1 / 2) (1 / 8) ∨
        ∃ (y : Matrix (Fin k) (Fin (n + 1)) F → ℝ) (B : Finset (Fin (n + 1))),
          M.Invariant y B (n ^ c) ∧ B.card ≤ 2 ∧ 1 / (n / ε) ^ c ≤ Var y := by
  refine ⟨30, fun F _ _ _ M n k D ε hn room hD rankError gap => ?_⟩
  have field : (1 : ℝ) < card F := Nat.one_lt_cast.2 Fintype.one_lt_card
  have two : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have pos : 0 < ε := lt_of_lt_of_le (by positivity) rankError
  have small : ε ≤ 1 := gap.trans (advantage_le_one D)
  rw [mul_div_assoc] at rankError
  have le : k ≤ n := (pow_le_pow_iff_right₀ field).1 ((div_le_one (by positivity)).1 (by linarith))
  have := Nat.le_self_pow two_ne_zero n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : M.Fits (Fin n) := ⟨by rw [Fintype.card_fin]; omega⟩
  have : M.Fits (Fin k) := ⟨by rw [Fintype.card_fin]; omega⟩
  -- All bounds are powers of `x = n / ε`.
  obtain ⟨x, hx⟩ : ∃ x, n / ε = x := ⟨_, rfl⟩
  have length : n ≤ x := hx ▸ le_div_self (by positivity) pos small
  have large : 2 ≤ x := two.trans length
  have columns : n + 1 ≤ x ^ 2 := by nlinarith only [length, large]
  have constant (e : ℕ) {C : ℝ} (bound : C ≤ 2 ^ e) : C ≤ x ^ e := bound.trans (pow_le_pow_left₀ zero_le_two large e)
  obtain ⟨δ, hδ, cost, separates⟩ := exists_pairTest le hD
  obtain ⟨W, blurred⟩ := hδ.exists_sensitive .univ (m := 1) le_rfl
  rw [hybrid_empty, hybrid_univ, Fintype.card_fin, Nat.cast_one] at blurred
  have sensitive : 1 / x ^ 3 ≤ sensitivity (blur δ W) :=
    calc 1 / x ^ 3 = 1 / (x * x * x) := by ring
      _ ≤ 1 / (2 * n * x) := by gcongr
      _ = ε / 2 / n ^ 2 := by rw [← hx]; field_simp
      _ ≤ _ := (div_le_iff₀' (by positivity)).2 (by linarith)
  rw [hx]
  by_cases flat : ∀ i j, Var (fun Y => columnTest (blur δ W) i j Y Y) ≤ 1 / x ^ 30
  · refine .inl (((hδ.blur W).finds_of_variance_le (estimates_blur W cost) (by norm_num) (by positivity)
      (div_le_one_of_le₀ (constant 3 (by norm_num)) (by positivity)) sensitive flat).mono ?_ le_rfl (le_sub_comm.1 ?_))
    · calc _ = 33600 * (n + 1) ^ 4 * x ^ 6 := by field_simp; norm_num
        _ ≤ x ^ 16 * (x ^ 2) ^ 4 * x ^ 6 := by gcongr; exact constant 16 (by norm_num)
        _ = _ := by ring
    · calc _ ≤ (x ^ 2) ^ 2 * (1 / x ^ 30 / (1 / x ^ 3 / 4) ^ 2) := by gcongr
        _ = 16 / x ^ 20 := by field_simp; norm_num
        _ ≤ 16 / 2 ^ 20 := by gcongr
        _ ≤ _ := by norm_num
  · simp only [not_forall, not_le] at flat
    obtain ⟨i, j, varies⟩ := flat
    exact .inr ⟨_, _, ((hδ.blur W).invariant (estimates_blur W cost) i j).mono (by grw [← two]; norm_num),
      Finset.card_le_two, varies.le⟩

end SearchToDecision
