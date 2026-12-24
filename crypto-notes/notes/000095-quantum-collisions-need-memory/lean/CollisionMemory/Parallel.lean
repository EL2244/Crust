import CollisionMemory.OneCollision
import CollisionMemory.Parallel.Rounds
import CollisionMemory.Parallel.Sequential

/-!
# Parallel machines (Proposition 4.1)

A machine with `D` rounds and space `S` can be simulated with `O(DS)` queries, so the trade-off gives `D²S³ ≥ N ^ (1 - o(1))`.
The bound for parallel queries with any memory gives `D³S² = Ω(N)`. Multiplying the two gives a bound on `(DS)⁵`.
-/

noncomputable section
namespace CollisionMemory
open Filter Shared.Quantum

/-- The two bounds for one machine. Here `b` is the number of bits in a value. -/
theorem Parallel.two_bounds {M N D S w b : ℕ} [NeZero N] {p : ℝ} (S_pos : 1 ≤ S) (hw : w ≤ S) (bits : N ≤ 2 ^ b)
    {A : Algorithm (Fin w → Fin M) (Fin w → Fin N) (Fin M × Fin M)} (within : A.Within D S)
    (success : p ≤ (unif (Fin M → Fin N)).ex fun f => A.prob (f ∘ ·) (IsCollision f)) :
    (∃ B : CollisionFinder M N, B.Within (D * (4 * S)) ((b + 1) * S) ∧ p ≤ collisionProb B) ∧
      p ≤ 32 * (D + 1) ^ 3 * S ^ 2 / N := by
  -- Fix the best coins.
  obtain ⟨P, mem, best⟩ := Law.exists_mem_ex_le A fun P : Program _ _ _ =>
    (unif (Fin M → Fin N)).ex fun f => P.prob (f ∘ ·) (IsCollision f)
  replace success := (success.trans_eq (Law.ex_comm _ A _)).trans best
  obtain ⟨E, _, G, out, state, prob⟩ := P.exists_queryState
  replace state := state.mono (within.1 P mem) (within.2 P mem)
  simp only [prob] at success
  refine ⟨?_, by simpa only [Fintype.card_fin] using success.trans (Parallel.collision_le state hw S_pos out)⟩
  have : Nonempty (Fin M) := (state.isState 0).nonempty.map fun e => (out e).1
  obtain ⟨B, queries, memory, same⟩ := Parallel.exists_program state out
  have only {P} (h : P ∈ Law.support (Law.pure B)) : P = B := Finset.mem_singleton.1 (Law.support_pure B ▸ h)
  refine ⟨Law.pure B, ⟨fun _ h => only h ▸ queries.trans (Nat.mul_le_mul_left _ (by omega)),
    fun _ h => only h ▸ memory.trans ?_⟩, success.trans_eq (Law.ex_congr _ fun f => (same f (IsCollision f)).symm)⟩
  rw [Fintype.card_fin, Nat.succ_mul, pow_add, pow_mul]
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (NeZero.pos N) hw).trans (Nat.pow_le_pow_left bits S))

/-- **A parallel machine needs a product `N ^ (2/5 - o(1))` of time and hardware.** -/
theorem parallel_tradeoff : ParallelTradeoff := by
  intro p hp ε hε
  have large (C : ℝ) : ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) ^ ε := by growth
  have log_small (a : ℝ) (ha : 0 < a) : ∀ᶠ N : ℕ in atTop, 16 * (Real.logb 2 N + 2) ≤ (N : ℝ) ^ a := by growth
  filter_upwards [collision_tradeoff p hp _ (half_pos hε), large (256 / p), log_small _ (half_pos hε)]
    with N tradeoff const log
  intro _ M D D_pos S S_pos w hw A within success
  have N1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.pos N)
  have N0 : (0 : ℝ) < N := by linarith
  obtain ⟨simulation, rounds⟩ := Parallel.two_bounds S_pos hw (Nat.le_pow_clog one_lt_two N) within success
  have first : (N : ℝ) ^ (1 - ε) ≤ (D : ℝ) ^ 2 * S ^ 3 := by
    rw [show 1 - ε = 1 - ε / 2 - ε / 2 by ring, Real.rpow_sub N0, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := tradeoff _ (Nat.mul_pos D_pos (by omega)) _ (Nat.mul_pos (Nat.succ_pos _) S_pos) ⟨M, simulation⟩
      _ = (D : ℝ) ^ 2 * S ^ 3 * (16 * (Nat.clog 2 N + 1)) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.clog_two_lt_logb_add_one N]) (by positivity)
  have second : (N : ℝ) ^ (1 - ε) ≤ (D : ℝ) ^ 3 * S ^ 2 := by
    have D1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 D_pos
    rw [Real.rpow_sub N0, Real.rpow_one, div_le_iff₀ (by positivity)]
    calc (N : ℝ) ≤ 32 * (D + 1) ^ 3 * S ^ 2 / p := (le_div_iff₀' hp).2 ((le_div_iff₀ N0).1 rounds)
      _ ≤ 32 * (D + D) ^ 3 * S ^ 2 / p := by gcongr
      _ = D ^ 3 * S ^ 2 * (256 / p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left const (by positivity)
  refine ⟨first, le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_⟩
  calc ((N : ℝ) ^ (2 / 5 - ε)) ^ 5 ≤ (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ (1 - ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul N0.le, ← Real.rpow_add N0]
        exact Real.rpow_le_rpow_of_exponent_le N1 (by push_cast; linarith)
    _ ≤ _ := mul_le_mul first second (by positivity) (by positivity)
    _ = _ := by ring

end CollisionMemory
