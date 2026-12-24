import CollisionMemory.Attained.Repeating
import CollisionMemory.Attained.TableAndSearch
import CollisionMemory.ManyCollisions.Disjoint

/-!
# Repeated search attains the curve for many collisions

This is the algorithm of Hamoudi and Magniez. A table of `s` values serves for up to `s` searches, of about `√(N/s)` queries
each. We run `O(k lg² N)` searches, so that `k` of the collisions that they find are disjoint.
-/

noncomputable section
namespace CollisionMemory
namespace Search

/-- The number of collisions is at most `n` and has a mean of order `n`, so it is of order `n` with constant probability. -/
theorem Finds.exists_algorithm {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    [Fintype I] [DecidableEq I] {cost : ℝ} {n T S K : ℕ} {region : X × X → Prop} {x₀ : X}
    (h : Finds cost n region fun _ : X → Y => resting x₀ (0 : I → Y)) (queries : cost ≤ T)
    (space : Fintype.card ((X × Y) × (I → Y)) ≤ 2 ^ S) (K_pos : 1 ≤ K) (enough : 20000 * K ≤ n) :
    ∃ A : Algorithm X Y (Finset (X × X)), A.Within T S ∧ A.WriteOnly ∧ 1 / 20000 ≤ distinctCollisionsProb K A := by
  obtain ⟨q, μ, few, prints, sound, many⟩ := h
  obtain ⟨A, within, writeOnly, output⟩ :=
    prints.exists_algorithm (fun _ => isState_resting _ _) (Nat.cast_le.1 (few.trans queries)) space
  refine ⟨A, within, writeOnly, ?_⟩
  have markov (f : X → Y) : ((μ f).ex fun pairs => pairs.card) ≤
      K + n * A.prob f fun pairs => (∀ p ∈ pairs, IsCollision f p) ∧ K ≤ pairs.card := by
    rw [output, Law.pr, ← Law.ex_const_mul, ← Law.ex_const (μ f) K, ← Law.ex_add]
    refine Law.ex_mono_support _ fun pairs mem => ?_
    obtain ⟨le, all⟩ := sound f pairs mem
    split_ifs with large
    · exact_mod_cast (by omega : pairs.card ≤ K + n * 1)
    · simpa using (not_le.1 (not_and.1 large fun p hp => (all p hp).1)).le
  have mean := many.trans (Law.ex_mono _ markov)
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← distinctCollisionsProb] at mean
  have enough' : 20000 * (K : ℝ) ≤ n := by exact_mod_cast enough
  exact le_of_mul_le_mul_left (a := (n : ℝ)) (by linarith) (Nat.cast_pos.2 (by omega))

/-- There is room for `n` searches, with `a` tables and `u` parts of `r` positions. The searches dominate the cost. -/
theorem exists_layout {N n s : ℕ} (few : 42 * n ≤ N) (s_pos : 1 ≤ s) (cube : s ^ 3 ≤ n ^ 2 * N) :
    ∃ a u r : ℕ, n ≤ a * u ∧ a * s + u * r ≤ N ∧ s ≤ N ∧ N ≤ 2 * (r * s) ∧
      a * (s + 2 + u * (2 * √(N / s) + 2)) ≤ 17 * n * √(N / s) := by
  have small : 12 * s ≤ N := le_of_pow_le_pow_left₀ three_ne_zero N.zero_le (by
    linarith [Nat.mul_le_mul_right N (Nat.pow_le_pow_left few 2), (n ^ 2 * N).zero_le])
  obtain ⟨a, u, enough, searches, parts, tables⟩ : ∃ a u, n ≤ a * u ∧ a * u ≤ 2 * n ∧ u ≤ s ∧ a * s ≤ s + 2 * n := by
    rcases le_total n s with le | le
    · exact ⟨1, n, by omega⟩
    · refine ⟨n / s + 1, s, ?_⟩
      have := Nat.div_add_mod' n s
      have := Nat.mod_lt n s_pos
      rw [Nat.succ_mul]
      omega
  obtain ⟨r, large, tight⟩ : ∃ r, N ≤ 2 * (r * s) ∧ r * s ≤ N / 2 + s := by
    refine ⟨N / 2 / s + 1, ?_⟩
    have := Nat.div_add_mod' (N / 2) s
    have := Nat.mod_lt (N / 2) s_pos
    rw [Nat.succ_mul _ s]
    omega
  have used : u * r ≤ r * s := Nat.mul_comm r s ▸ Nat.mul_le_mul_right r parts
  refine ⟨a, u, r, enough, by omega, by omega, large, ?_⟩
  have s_real : (0 : ℝ) < s := Nat.cast_pos.2 s_pos
  have one_le : 1 ≤ √(N / s) := Real.one_le_sqrt.2 ((one_le_div s_real).2 (Nat.cast_le.2 (by omega)))
  have table : s ≤ n * √(N / s) := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ s_real]
    exact_mod_cast cube)
  have searches : (a * u : ℝ) ≤ 2 * n := by exact_mod_cast searches
  have tables : (a * s : ℝ) ≤ s + 2 * n := by exact_mod_cast tables
  have a_le : (a : ℝ) ≤ a * s := by exact_mod_cast Nat.le_mul_of_pos_right a s_pos
  linarith [mul_le_mul_of_nonneg_right searches (zero_le_one.trans one_le), mul_le_mul_of_nonneg_left one_le n.cast_nonneg]

end Search

open Search Filter in
theorem many_collisions_attained : ManyCollisionsAttained := by
  refine ⟨1 / 40000, by norm_num, 4000000, ?_⟩
  filter_upwards [eventually_ge_atTop ⌈40000 * Real.exp 4⌉₊, eventually_ge_atTop 2]
    with N large two_le _ k s k_pos few s_pos cube
  obtain ⟨L, log, L_pos, L_le⟩ := exists_bits two_le
  -- We look for `K` distinct collisions.
  obtain ⟨K, k_le, many, K_le⟩ : ∃ K : ℕ, k ≤ K ∧ L ^ 2 * (k - 1) < K ∧ K ≤ (2 * Real.logb 2 N) ^ 2 * k :=
    ⟨L ^ 2 * k, Nat.le_mul_of_pos_left k (Nat.pow_pos L_pos), Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos L_pos),
      by push_cast; gcongr⟩
  have K_nonneg : (0 : ℝ) ≤ K := K.cast_nonneg
  obtain ⟨a, u, r, enough, room, small, parts, cost⟩ := exists_layout (N := N) (n := 20000 * K)
    (Nat.cast_le (α := ℝ).1 (by push_cast; linarith)) s_pos (cube.trans (by gcongr; omega))
  have : Nonempty (Fin s) := ⟨⟨0, s_pos⟩⟩
  have finds := Finds.tables (Y := Fin N) (I := Fin s) (0 : Fin N) (a := a) (u := u) (r := r)
  simp only [Fintype.card_fin] at finds
  obtain ⟨S, fits, space⟩ := exists_qubits two_le s_pos
  refine ((finds room small parts).exists_algorithm (cost.trans (le_trans ?_ (Nat.le_ceil _)))
    (fits.trans (Nat.pow_le_pow_right two_pos (Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil (4000000 * s * Real.logb 2 N))))))
    (k_pos.trans k_le) enough).imp fun A ⟨within, writeOnly, success⟩ => ⟨within, writeOnly, ?_⟩
  · push_cast
    linarith [mul_le_mul_of_nonneg_right K_le (Real.sqrt_nonneg (N / s)), mul_nonneg K_nonneg (Real.sqrt_nonneg (N / s))]
  · linarith [(S.cast_nonneg : (0 : ℝ) ≤ S)]
  · have rare : Real.exp 4 / N ≤ 1 / 40000 :=
      (div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos N))).2 (by linarith [Nat.ceil_le.1 large])
    linarith [distinctCollisionsProb_le A le_rfl log many]

end CollisionMemory
