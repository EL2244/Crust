import CliqueToHypergraph.Table.Guessing
import CliqueToHypergraph.Table.Sums

/-!
# The entries inside the clique need only be uncorrelated (Section 2.3)

We sum the forged table over its extra vertices, which makes the entries independent, and hand the result to the solver
under every guess. There are so many extra vertices that the sums of the planted entries are all practically equal.
These are steps 3 and 4 of Construction 5.2, with signs in place of Gaussians.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

/-- The scale of a sum over the extra vertices: a constant times the square root of the number of its terms. -/
def sumScale (d n : ℕ) : ℝ := 4 * (2 * √n) ^ extra d

/-- Summing over the extra vertices gives independent signs, and loses only a power of `α` in the bias. -/
theorem close_sum_over_extra {d n : ℕ} (hn : 0 < n) {α μ₀ μ : ℝ} (hα : 0 < α) (pos : 0 < μ₀) (le_one : μ₀ ≤ 1)
    (le : μ₀ ≤ μ) {Y : Finset (Fin n)} {Y' : Fin (extra d) → Finset (Fin n)} (dense : ∀ b, α * √n ≤ (Y' b).card)
    (sparse : ∀ b, (Y' b).card ≤ 2 * √n) {means : Law (Entry d n → ℝ)}
    (h : PairwiseBiased (fun J : Entry d n => J.1.1 ⊆ Y ∧ ∀ b, J.2 b ∈ Y' b) μ means) :
    ∃ b, μ₀ * α ^ extra d / (8 * 2 ^ extra d) ≤ b ∧ b ≤ 1 ∧
      Close (1 / n) ((means.bind signs).bind (sumUp (sumScale d n))) (planted b fun σ : Support d n => σ.1 ⊆ Y) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have root := Real.sqrt_pos.2 hn
  have hL : 0 < sumScale d n := by unfold sumScale; positivity
  simp only [← Fintype.mem_piFinset] at h
  have count : ((Fintype.piFinset Y').card : ℝ) = ∏ b, ((Y' b).card : ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
  have many : (α * √n) ^ extra d ≤ (Fintype.piFinset Y').card := by
    simpa only [count, prod_const, card_univ, Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun _ _ => (mul_pos hα root).le) fun b _ => dense b
  have few : (Fintype.piFinset Y').card ≤ (2 * √n) ^ extra d := by
    simpa only [count, prod_const, card_univ, Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun _ _ => Nat.cast_nonneg _) fun b _ => sparse b
  have signal : 0 ≤ (α * √n) ^ extra d := by positivity
  have terms : ((n : ℝ) ^ (d + 1)) ^ 2 ≤ (2 * √n) ^ extra d :=
    calc _ = ((√n ^ 2) ^ (d + 1)) ^ 2 := by rw [Real.sq_sqrt hn.le]
      _ = √n ^ extra d := by unfold extra; ring
      _ ≤ _ := pow_le_pow_left₀ root.le (by linarith) _
  have quiet : 8 * Fintype.card (Fin (extra d) → Fin n) ≤ sumScale d n ^ 2 := by
    have e : (Fintype.card (Fin (extra d) → Fin n) : ℝ) = (((n : ℝ) ^ (d + 1)) ^ 2) ^ 2 := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, extra]; ring
    rw [e, sumScale, mul_pow]
    linarith [pow_le_pow_left₀ (sq_nonneg _) terms 2, sq_nonneg ((2 * √n) ^ extra d)]
  obtain ⟨b, large, bounded, close⟩ := close_sumUp (inside := fun σ : Support d n => σ.1 ⊆ Y) h hL quiet
    (a := (α * √n) ^ extra d * μ₀ / sumScale d n) (by positivity)
    ((div_le_iff₀ hL).2 (by unfold sumScale; linarith [mul_le_of_le_one_right signal le_one]))
    (div_le_div_of_nonneg_right (mul_le_mul many le pos.le (Nat.cast_nonneg _)) hL.le)
  refine ⟨b, le_of_eq_of_le ?_ large, bounded, close.mono ?_⟩
  · rw [sumScale, mul_pow, mul_pow]
    field_simp
    norm_num
  have below : (2 * √n) ^ extra d ≤ sumScale d n := by unfold sumScale; linarith
  have deviation : √(Fintype.piFinset Y').card / sumScale d n ≤ 1 / (n : ℝ) ^ (d + 1) :=
    calc _ ≤ √(sumScale d n) / sumScale d n := by grw [few.trans below]
      _ = 1 / √(sumScale d n) := Real.sqrt_div_self'
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (Real.le_sqrt_of_sq_le (terms.trans below))
  have nonneg := div_nonneg (Real.sqrt_nonneg (Fintype.piFinset Y').card) hL.le
  calc _ ≤ ((n ^ d : ℕ) : ℝ) * (1 / (n : ℝ) ^ (d + 1)) :=
        mul_le_mul (Nat.cast_le.2 Support.card_le) (by linarith) (by linarith) (Nat.cast_nonneg _)
    _ = _ := by push_cast; rw [pow_succ]; field_simp

/-- A solver for planted tables gives a circuit that lists a rich set from every table of the higher order that has fair
signs outside the clique and uncorrelated signs inside, whatever their bias `μ ≥ μ₀` and the size of the clique are. -/
theorem lists_of_tableSolvable (d : ℕ) : ∃ K : ℕ, ∀ (n s Z : ℕ) (α μ₀ θ T p : ℝ), K ≤ n → n ≤ Z → 0 < α → 0 < μ₀ →
    μ₀ ≤ 1 → K * |θ| ≤ μ₀ * α ^ extra d → T ≤ √(√n) → TableSolvable d n s θ Z p →
    ∃ win : (Entry d n → Bool) → Finset (Fin n) → ℝ, Lists (Z ^ K) T win ∧
      ∀ (Y : Finset (Fin n)) (Y' : Fin (extra d) → Finset (Fin n)), s ≤ Y.card →
        (∀ b, α * √n ≤ (Y' b).card) → (∀ b, (Y' b).card ≤ 2 * √n) →
      ∀ μ means, μ₀ ≤ μ → PairwiseBiased (fun J : Entry d n => J.1.1 ⊆ Y ∧ ∀ b, J.2 b ∈ Y' b) μ means →
        p - 0.001 ≤ (means.bind signs).ex (win · Y) := by
  obtain ⟨k, independent⟩ := lists_of_independent d
  obtain ⟨k', summing⟩ : ∃ k', ∀ (n Z : ℕ) (T : ℝ) (win : (Support d n → Bool) → Finset (Fin n) → ℝ), 2 ≤ Z → n ≤ Z →
      Lists (Z ^ k) T win → Lists (Z ^ k') T fun (x : Entry d n → Bool) Y => (sumUp (sumScale d n) x).ex (win · Y) := by
    apply Exists.intro
    intro n Z T win hZ hn lists
    apply Lists.mono
    · unfold sumUp; easy_rules [lists.after]
    · poly_size
  obtain ⟨K, hK⟩ : ∃ K, max (8 * 2 ^ extra d * (2 * d ^ d)) (max k' 2000) ≤ K := ⟨_, le_rfl⟩
  rw [max_le_iff, max_le_iff] at hK
  obtain ⟨dilution, exponent, threshold⟩ := hK
  refine ⟨K, fun n s Z α μ₀ θ T p hn hZ hα pos le_one faint hT solvable => ?_⟩
  obtain ⟨win, lists, succeeds⟩ := independent n s Z θ T p (by omega) hZ hT solvable
  refine ⟨_, (summing n Z T win (by omega) hZ lists).mono (Nat.pow_le_pow_right (by omega) exponent),
    fun Y Y' hY dense sparse μ means le h => ?_⟩
  obtain ⟨b, large, bounded, close⟩ := close_sum_over_extra (by omega) hα pos le_one le dense sparse h
  have faint : 2 * ((d ^ d : ℕ) * |θ|) ≤ μ₀ * α ^ extra d / (8 * 2 ^ extra d) := by
    refine (le_div_iff₀ (by positivity)).2 (le_trans ?_ faint)
    exact le_of_eq_of_le (by push_cast; ring) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 dilution) (abs_nonneg θ))
  have succeeds := succeeds Y b hY (lt_of_lt_of_le (by positivity) large) bounded (faint.trans large)
  have small : 1 / (n : ℝ) ≤ 1 / 2000 := by gcongr; exact_mod_cast threshold.trans hn
  have near := (abs_le.1 (close.abs_ex_sub_le (lists.nonneg · Y) (lists.le_one · Y))).1
  rw [Law.ex_bind] at near
  linarith

end CliqueToHypergraph
