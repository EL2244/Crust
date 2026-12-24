import RingLPN.Detector.Efficient
import RingLPN.Many.Squaring
import RingLPN.Solver.Attempt
import Shared.Complexity.PolyTime.Calculus.MoreNumbers

/-! # Solving with polynomially many samples (Proposition 6.1)

Each candidate for the secret comes from one system of kept equations. The paper stops a system at `n + 2` equations. We guess
the number of trials that keeps about `2 n`, so that the trials stay independent. -/

noncomputable section
namespace RingLPN.Many
open Complexity Cryptography Filter Real

/-- A bound on the number of estimates in a trial, and on the number of trials in a system. It is `3 n / V²` for the least
possible `V`. -/
def budget (c n : ℕ) : ℕ := 3 * n * (n ^ (2 * c + 4)) ^ 2

@[ptime] theorem ptime_budget {α : Type} {e : α → Tree} {n : α → ℕ} (c : ℕ) (hn : PTime e n) :
    PTime e fun a => budget c (n a) := by unfold budget; ptime

/-- The guess: the hybrid `(i, t)`, the number of parts `K`, the level `k`, and the number of trials in a system. -/
abbrev Guess (c : ℕ) (p : Nat.Primes × ℕ) : Type :=
  Fin p.2 × Fin (p.1.val ^ 2) × Fin (p.1.val + 1) × Fin (p.1.val + 1) × Fin (budget c p.1 + 1)

/-- There are `ℓ` samples for each estimate in each trial of each of `n ^ b` systems. -/
abbrev Index (c b : ℕ) (p : Nat.Primes × ℕ) : Type :=
  Fin (p.1.val ^ b) × Fin (budget c p.1) × Fin (budget c p.1 + 1) × Fin p.2

/-- Collect `J` systems of kept equations, from `M` trials each, and solve them. -/
def candidates {n ℓ J T N : ℕ} [NeZero n] (trial : (Fin N → Samples n ℓ) → Law (Option (Equation n))) (M : Fin (T + 1))
    (S : Fin J × Fin T × Fin N × Fin ℓ → R n × R n) : Law (List (R n)) :=
  (Law.pi fun system : Fin J =>
    (Law.pi fun r : Fin M.val => trial fun u i => S (system, r.castLE M.is_le, u, i)).map solveKept).map List.ofFn

/-- The solver of Proposition 6.1, for one guess. -/
def attempt (c b : ℕ) : Attempt (Guess c) (Index c b) := fun _ μ (i, t, K, k, M) D =>
  candidates (trial (estimateScore (symmetrized D i t) i K μ k (K - (k + 2)) 0) i) M

/-- On independent samples, the systems and their trials are independent. -/
theorem law_candidates {n ℓ J T N : ℕ} [NeZero n] (trial : (Fin N → Samples n ℓ) → Law (Option (Equation n)))
    (M : Fin (T + 1)) (χ : Law (R n × R n)) : (χ.iid (Fin J × Fin T × Fin N × Fin ℓ)).bind (candidates trial M) =
      ((((((χ.iid (Fin ℓ)).iid (Fin N)).bind trial).iid (Fin M.val)).map solveKept).iid (Fin J)).map List.ofFn := by
  have nested : χ.iid (Fin J × Fin T × Fin N × Fin ℓ) =
      ((((χ.iid (Fin ℓ)).iid (Fin N)).iid (Fin T)).iid (Fin J)).map fun S x => S x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    rw [Law.iid, Law.pi_uncurry, Law.pi_uncurry, Law.pi_uncurry, Law.pi_map, Law.pi_map, Law.pi_map, Law.map_map, Law.map_map]
  rw [nested, Law.map_bind]
  generalize (χ.iid (Fin ℓ)).iid (Fin N) = ψ
  simp only [Law.iid]
  rw [Law.pi_bind, ← Law.pi_map_comp (fun _ : Fin T => ψ) (Fin.castLE_injective M.is_le), Law.map_bind, Law.bind_map,
    Law.pi_bind, Law.bind_map]
  rfl

theorem implementable (c b : ℕ) : (attempt c b).Implementable := by
  intro α e Q _ O p μ g D S hp hμ hg hD hS
  unfold attempt candidates trial fire solveKept
  ptime [PTime.sumInt]

/-- **Proposition 6.1.** Split the errors into `K` parts. If `V` grows by at most `ρ` at some level, then a system has about
`ν = ρ (w / K)² / n` wrong equations, and for `ν = O(log n)` polynomially many systems suffice. -/
theorem succeeds {c B : ℕ} {most : ℕ → ℝ} {K : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, 3 ≤ K n ∧ K n ≤ lg n ^ 2 ∧
      ∃ ρ ≥ 1, (n : ℝ) ^ (2 * c + 4) ≤ ρ ^ (K n - 2) ∧ ρ * (most n / K n) ^ 2 ≤ B * n * log n) :
    (attempt c (216 * B + 1)).Succeeds c (fun n => lg n ^ 2) most K := by
  have sizes : ∀ᶠ n : ℕ in atTop, lg n ^ 2 ≤ n ∧ 72 * B * log n ≤ n ∧ exp (-(n / 2 : ℝ)) ≤ 1 / 5 ∧
      exp (-(n / 4 : ℝ)) ≤ 1 / (2 * (n : ℝ) ^ (216 * B)) := by growth
  filter_upwards [h.primes, sizes.primes, exists_fingerprints c]
    with n ⟨three, parts, ρ, hρ, steep, quiet⟩ ⟨short, slow, sure, tiny⟩ marks
  intro ℓ μ D hℓ hleast hmost distinguishes s
  have two : (2 : ℝ) ≤ n := by exact_mod_cast n.2.two_le
  have n0 : (0 : ℝ) < n := cast_pos
  have K0 : (0 : ℝ) < K n := Nat.cast_pos.2 (by omega)
  have hμ : 1 ≤ μ := (le_mul_iff_one_le_right K0).1 (parts.trans hleast)
  have Kn : K n ≤ n := by exact_mod_cast parts.trans short
  -- choose the hybrid and the level
  obtain ⟨i, t, ht, long⟩ := marks ℓ (K n) μ D hℓ hμ hleast distinguishes
  have valid := detector_valid D i t (K n) hμ
  have V1 : 1 ≤ (n : ℝ) ^ (2 * c + 4) * (detector D i t (K n) μ).V 1 :=
    (one_le_sqrt.2 (by linarith)).trans ((div_le_iff₀' (by positivity)).1 long)
  obtain ⟨k, k1, hk, level⟩ := valid.exists_level (ρ := ρ) (m := K n - 2) (by linarith) (by omega)
    (V1.trans (mul_le_mul_of_nonneg_right steep (Detector.V_nonneg ..)))
  have ample : 3 * n ≤ budget c n * (detector D i t (K n) μ).V k ^ 2 := by
    have := one_le_pow₀ (n := 2)
      (V1.trans (mul_le_mul_of_nonneg_left (valid.V_mono k1 (show k ≤ K n by omega)) (by positivity)))
    simpa only [budget, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, mul_assoc] using
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 3 * n) this
  -- a trial squares the error rate
  obtain ⟨κ, ⟨often, κ1⟩, q, ⟨q0, squared⟩, trials⟩ :=
    squares_error_rate (N := budget c n) D i t s hμ hρ (by omega) level (by linarith)
  have plenty : 3 * n ≤ budget c n * κ := ample.trans (by gcongr)
  have κ0 : 0 < κ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) plenty) (Nat.cast_nonneg _)
  have clean : n * q ≤ 36 * B * log n :=
    have small : μ ≤ 3 * (most n / K n) := by rwa [← mul_div_assoc, le_div_iff₀' K0]
    calc n * q ≤ n * (2 * ρ * (μ / n) * (μ / (n / 2))) := by gcongr; exact squared.trans (by gcongr; linarith)
      _ = 4 / n * (ρ * μ ^ 2) := by field_simp; ring
      _ ≤ 4 / n * (ρ * (3 * (most n / K n)) ^ 2) := by gcongr
      _ = 36 / n * (ρ * (most n / K n) ^ 2) := by ring
      _ ≤ 36 / n * (B * n * log n) := by gcongr
      _ = 36 * B * log n := by field_simp
  -- one system gives the secret with noticeable probability
  have above : 2 * n ≤ ⌈2 * n / κ⌉₊ * κ := (div_le_iff₀ κ0).1 (Nat.le_ceil _)
  have below : ⌈2 * n / κ⌉₊ * κ ≤ 3 * n := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * n / κ)).le κ0.le
    rw [add_mul, div_mul_cancel₀ _ κ0.ne'] at this
    linarith
  have system := le_pr_solveKept (n := n) κ0.le κ1 q0 (le_of_mul_le_mul_left (by linarith) n0) above below s
  have flawless : 2 * (1 / (2 * (n : ℝ) ^ (216 * B))) ≤ exp (-(6 * n * q)) :=
    calc _ = exp (-((216 * B : ℕ) * log n)) := by rw [exp_neg, exp_nat_mul, exp_log n0]; field_simp
      _ ≤ _ := exp_le_exp.2 (by push_cast; linarith)
  have unique : 2 ^ n.val * exp (-n) ≤ exp (-(n / 4 : ℝ)) := by
    rw [← exp_log two_pos, ← exp_nat_mul, ← exp_add]
    exact exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le n0.le])
  -- so one of the systems does
  refine ⟨(i, ⟨t, ht⟩, ⟨K n, Nat.lt_succ_of_le Kn⟩, ⟨k, show k < n + 1 by omega⟩, ⟨⌈2 * n / κ⌉₊, Nat.lt_succ_of_le
    (Nat.ceil_le.2 ((div_le_iff₀ κ0).2 (le_trans (by linarith) plenty)))⟩), ?_⟩
  simp only [attempt]
  rw [law_candidates]
  refine le_trans ?_ (le_pr_mem_ofFn _ s (p := 1 / (2 * (n : ℝ) ^ (216 * B))) ?_)
  · rw [show ((n ^ (216 * B + 1) : ℕ) * (1 / (2 * (n : ℝ) ^ (216 * B))) : ℝ) = n / 2 by push_cast; field_simp; ring]
    linarith
  · rw [← trials] at system
    exact le_trans (by linarith) system

end RingLPN.Many
