import AverageThreeSum.Moduli
import AverageThreeSum.Sums
import AverageThreeSum.Sums.Integers

/-!
# Theorem 1.1 and its variants

These are cases of the theorem for sums. For lists of integers the modulus is `2 n³ + 1`, and `ρ = 3`.
-/

namespace AverageThreeSum

variable {cost : Cost} {p x ϑ τ : ℝ}

/-- Theorem 1.1 holds length by length, with `n = ⌊N ^ (1 / 3)⌋`, and for a solver whose success is a negative power of
`n`. -/
theorem reduces_to_random_lists (linear : 1 ≤ ϑ) (nonneg : 0 ≤ x) (lt : 2 - (2 - ϑ - 2 * x) / 6 < τ) :
    ∀ Q ∈ [threeSum, threeListSum], ∀ c, Reduces cost (Q c) τ randomThreeSum ϑ x (1 / 3) := by
  intro Q problem c
  obtain ⟨δ, _, _⟩ := exists_between (sub_pos.2 lt)
  have residues := (sums 3 (fun n => 2 * n ^ 3 + 1) le_rfl orderBetween_odd Q problem c).reduces
    cost _ (ϑ + δ) (x + δ) τ (1 / 3) .search (by linarith) (by linarith) (by norm_num)
    (by norm_num; linarith)
  push_cast at residues
  exact residues.of_modulo (by norm_num) linear (by linarith) (by linarith)

theorem HasSolver.threeSum (h : HasSolver cost randomThreeSum ϑ fun _ => p) (pos : 0 < p) (linear : 1 ≤ ϑ)
    (lt : 2 - (2 - ϑ) / 6 < τ) : ∀ Q ∈ [threeSum, threeListSum], ∀ c, Solvable cost (Q c) τ := by
  intro Q problem c
  obtain ⟨δ, small, _⟩ := exists_between (sub_pos.2 lt)
  exact (reduces_to_random_lists (by linarith) small.le (by linarith) Q problem c).solvable (by norm_num)
    (h.weak pos δ small)

theorem main : Main := fun _ _ _ _ _ pos solver _ _ c =>
  solver.threeSum pos (by linarith) (by linarith) threeSum (by simp) c

theorem main_for_xor : MainForXor := fun cost ε _ _ _ pos solver _ _ c =>
  have reduction := xors 3 _ le_rfl (orderBetween_two_pow 3 le_rfl) threeXor (by simp) c
  reduction.solvable cost _ (2 - ε) _ (.inl .search) (by linarith) (solver.weak pos) (by linarith)

theorem not_three_dvd_card (m : ℕ) : ¬ 3 ∣ Nat.card (ZMod (2 ^ m)) := fun divides =>
  absurd (Nat.prime_three.dvd_of_dvd_pow (m := 2) (n := m) (by simpa using divides)) (by decide)

theorem main_for_distinguishers : MainForDistinguishers := fun cost ρ ε _ three _ _ pos solver _ _ c =>
  have reduction := sums ρ (fun n => 2 ^ (ρ * n.log2)) (by exact_mod_cast three) (orderBetween_two_pow ρ three)
    threeSum (by simp) c
  reduction.solvable cost _ (2 - ε) _ (.inl (.plantedDecision (.of_forall fun _ => not_three_dvd_card _)))
    (by linarith) (solver.weak pos) (by rw [sub_sub_cancel]; linarith)

end AverageThreeSum
