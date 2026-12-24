import AnyHardCode.Exponential.FalseSymmetry.LocalMaps
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Concentration.HammingBall
import Shared.Probability.Entropy.Binary

/-! # The parameters of the solver

The solver may spend a time polynomial in `2^m`, where `m = n / A` is the size of the last classes. That is enough for maps
on a small multiple of `n / log n` points, and for guessing a constant number of sets of `n / ℓ` points. -/

noncomputable section
namespace AnyHardCode
open Finset Filter Real

/-- There are few sets of at most `k` elements. -/
theorem card_small_sets_le (A : Type) [Fintype A] (k : ℕ) :
    Fintype.card {M : Finset A // #M ≤ k} ≤ (Fintype.card A + 1) ^ k := by
  classical
  have bySize : ({M | #M ≤ k} : Finset (Finset A)) = (range (k + 1)).biUnion (powersetCard · univ) := by ext; simp
  grw [Fintype.card_subtype, bySize, card_biUnion_le, ← Nat.sum_choose_le_add_one_pow]
  simp

/-- For sets of a constant fraction of the points we need the sharper bound by entropy. -/
theorem card_sparse_sets_le {Ω : Type} [Fintype Ω] {q n B : ℕ} (card : Fintype.card Ω = n * q) (hq : 1 ≤ q) (hB : 1 ≤ B)
    (large : B ≤ n) : Fintype.card {M : Finset Ω // #M ≤ n / (6 * q * B) ^ 2} ≤ 2 ^ (n / B) := by
  let p : ℝ := 1 / (6 * q * B) ^ 2
  have half : p ≤ 1 / 2 := by unfold p; grw [← hq, ← hB]; norm_num
  have fraction : (n / (6 * q * B) ^ 2 : ℕ) ≤ Fintype.card Ω * p := by
    grw [Nat.cast_div_le, card, ← Nat.le_mul_of_pos_right n hq]
    simp [p, div_eq_mul_inv]
  have twice : n ≤ n / B * (2 * B) := by nlinarith [Nat.lt_mul_div_succ n hB, Nat.div_pos large hB]
  have entropy : Fintype.card Ω * binaryEntropy p ≤ (n / B : ℕ) := calc
    _ ≤ n * q * (3 * √p) := by grw [card, binaryEntropy_le_three_mul_sqrt (by positivity) (by linarith), Nat.cast_mul]
    _ = n / (2 * B) := by rw [sqrt_div' _ (by positivity), sqrt_one, sqrt_sq (by positivity)]; field
    _ ≤ _ := (div_le_iff₀ (by positivity)).2 (mod_cast twice)
  have count := card_small_subsets_le (by positivity) half {M : Finset Ω | #M ≤ n / (6 * q * B) ^ 2} fun M small => by
    grw [(mem_filter.1 small).2, fraction]
  rw [Fintype.card_subtype]
  exact mod_cast count.trans (rpow_le_rpow_of_exponent_le one_le_two entropy)

/-- The choices that the solver makes, for a set `Ω` of points with `q` in each of `n` columns. -/
structure SolverParameters (Ω : Type) [Fintype Ω] (q n ℓ d m : ℕ) : Type where
  /-- The number of points in a partial map. -/
  k : ℕ
  /-- The number of points that are marked at a time. -/
  b : ℕ
  /-- About the square root of the number of points. -/
  r : ℕ
  /-- The number of choices in one guess. -/
  N : ℕ
  /-- The number of guesses. -/
  R : ℕ
  root : 2 * Fintype.card Ω ≤ r * r
  room : r + (d + 3 * ℓ) * q + 6 ≤ k
  marks : k ≤ b
  short : k ≤ n
  blocks : n < ℓ * (b + 1)
  maps : Fintype.card (FewPairs Ω k) ≤ N
  sets : Fintype.card {M : Finset Ω // #M ≤ b} ≤ N
  guesses : 4 * Fintype.card Ω ^ 2 < (R + 1) * (m + 1) ^ 2
  scripts : N ^ R ≤ 2 ^ m
  table : (Fintype.card (Ω × Ω) + 1) ^ k ≤ 2 ^ m

theorem eventually_solverParameters {q A : ℕ} (hq : 0 < q) (hA : 0 < A) :
    ∃ (ℓ : ℕ) (α : ℝ), 0 < α ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d * logb 2 n ≤ α * n →
      ∀ (Ω : Type) [Fintype Ω], Fintype.card Ω = n * q → Nonempty (SolverParameters Ω q n ℓ d (n / A)) := by
  -- There are `R` guesses, each with `2^(n/B)` choices, and the maps have `k = n / (K log n)` points.
  let R := 4 * (q * A) ^ 2
  obtain ⟨B, B_pos, hB⟩ : ∃ B > 0, B = A * R := ⟨_, by positivity, rfl⟩
  obtain ⟨ℓ, ℓ_pos, hℓ⟩ : ∃ ℓ > 0, ℓ = (6 * q * B) ^ 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨K, K_pos, KB, Kℓ⟩ : ∃ K > 0, 3 * B ≤ K ∧ ℓ ≤ K := ⟨3 * B + ℓ, by omega⟩
  have large : ∀ᶠ n : ℕ in atTop, B ≤ n ∧ 1 ≤ Nat.log 2 n ∧ n * q * (n * q) + 1 ≤ 2 ^ (3 * Nat.log 2 n) ∧
      2 * (2 * q * (n.sqrt + 1) + 3 * ℓ * q + 6) ≤ n / (K * Nat.log 2 n) := by growth
  refine ⟨ℓ, 1 / (2 * q * K), by positivity, large.mono fun n ⟨nB, log_pos, pairs, room⟩ d hd Ω _ card => ?_⟩
  have columns : 2 * (d * q) ≤ n / (K * Nat.log 2 n) := (Nat.le_div_iff_mul_le (by positivity)).2 <| by
    rify
    calc _ = (2 * q * K * (d * Nat.log 2 n) : ℝ) := by ring
      _ ≤ 2 * q * K * (1 / (2 * q * K) * n) := by grw [natLog_two_le_logb, hd]
      _ = n := by field
  have small := Nat.div_mul_le_self n (K * Nat.log 2 n)
  generalize n / (K * Nat.log 2 n) = k at room columns small
  have marks : k ≤ n / ℓ := (Nat.le_div_iff_mul_le ℓ_pos).2 (by grw [← small, ← log_pos, ← Kℓ, mul_one])
  have table : (Fintype.card (Ω × Ω) + 1) ^ k ≤ 2 ^ (n / B) := by
    grw [Fintype.card_prod, card, pairs, ← pow_mul]
    grw [← KB] at small
    exact Nat.pow_le_pow_right two_pos ((Nat.le_div_iff_mul_le B_pos).2 (by linarith))
  have scripts : (2 ^ (n / B)) ^ R ≤ 2 ^ (n / A) := by
    rw [← pow_mul, hB, ← Nat.div_div_eq_div_mul]
    exact Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self ..)
  exact Nonempty.intro
    { k, R, marks, scripts
      b := n / ℓ
      r := 2 * q * (n.sqrt + 1)
      N := 2 ^ (n / B)
      root := by
        grw [mul_mul_mul_comm, ← Nat.lt_succ_sqrt n, ← Nat.le_mul_self (2 * q)]
        linarith
      room := by linarith
      short := marks.trans (Nat.div_le_self ..)
      blocks := Nat.lt_mul_div_succ n ℓ_pos
      maps := (card_small_sets_le _ k).trans table
      sets := hℓ ▸ card_sparse_sets_le card hq B_pos nB
      guesses := calc
        _ ≤ 4 * (A * (n / A + 1) * q) ^ 2 := by grw [card, ← Nat.lt_mul_div_succ n hA]
        _ = R * (n / A + 1) ^ 2 := by ring
        _ < _ := by gcongr; omega
      table := table.trans ((Nat.le_self_pow (by positivity) _).trans scripts) }

end AnyHardCode
