import ShortCollisions.ShortMessages.Stages
import Shared.LinearAlgebra.Logb

/-!
# The parameters of a stage

Write `b = N ^ β ≥ B lg N` and `Λ = N ^ η`. When `r` runs make `N ^ (1 - y)` queries in all, a stage divides their number by
`N ^ (η y)` and predicts `k ≈ 2 / y` landings. So the loss in the hitting set lemma is a fixed power of `Λ`, whatever `y` is, and the
number of ancestors grows by a fixed power of `b`.
-/

noncomputable section
namespace ShortCollisions.MD.Short
open Real

/-- What the proof uses about the paper's exponents `β` and `η`. -/
structure Regime (N : ℝ) (B : ℕ) (β η : ℝ) : Prop where
  large : 16 ≤ N
  blocks : B ≤ N ^ β
  log_le : lg N ≤ N ^ β
  pos : 0 < β
  inv_le : 1 ≤ β * lg N
  le : β ≤ η
  le_sq : β ≤ η ^ 2
  stages : 2 / β ≤ exp (η ^ 2 / β)

theorem four_le_lg {N : ℝ} (large : 16 ≤ N) : 4 ≤ lg N := by
  simpa using (le_logb_iff_pow_le (k := 4) one_lt_two (by linarith : 0 < N)).2 (by linarith)

/-- Constants are absorbed by powers. -/
theorem absorb {Λ : ℝ} (h : 4 ≤ Λ) (i j k : ℕ) (sum : k = i + j := by rfl) : 4 ^ i * Λ ^ j ≤ Λ ^ k := by
  rw [sum, pow_add]; gcongr

/-- A stage deletes about `z` times a fixed power of `Λ` edges. -/
theorem stageCost_le {Λ ν L z : ℝ} {n k : ℕ} (hΛ : 4 ≤ Λ) (hn : n ≤ 3 * Λ) (hk : k ≤ Λ) (hν₀ : 0 ≤ ν) (hν : ν ≤ 20 * Λ * Λ)
    (power : (3 * k * k * ν) ^ k ≤ Λ ^ 10) (hL : L ≤ 3 * Λ) (hz : 0 ≤ z) : stageCost n k ν L z ≤ Λ ^ 33 * (z + 3) := by
  have first : loss 2 (n * 2) ν ≤ Λ ^ 19 :=
    calc loss 2 (n * 2) ν ≤ 2 * (3 * Λ * 2) * (3 * 2 * (3 * Λ * 2) * (20 * Λ * Λ)) ^ 2 := by unfold loss; push_cast; gcongr
      _ ≤ Λ ^ 19 := by linarith [absorb hΛ 12 7 19, show 0 ≤ Λ ^ 7 by positivity]
  have second : loss k k ν ≤ 2 * Λ * Λ ^ 10 := by unfold loss; gcongr
  have : 0 ≤ loss 2 (n * 2) ν := by unfold loss; positivity
  have : 0 ≤ loss k k ν := by unfold loss; positivity
  calc stageCost n k ν L z ≤ Λ ^ 19 * (z + 3) + loss k k ν * (z + 3 + 3 * Λ * (Λ ^ 19 * (z + 3))) := by unfold stageCost; gcongr
    _ ≤ Λ ^ 19 * (z + 3) + 2 * Λ * Λ ^ 10 * (z + 3 + 3 * Λ * (Λ ^ 19 * (z + 3))) := by gcongr
    _ = (Λ ^ 19 + 2 * Λ ^ 11 + 6 * Λ ^ 31) * (z + 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [absorb hΛ 14 19 33, absorb hΛ 22 11 33, absorb hΛ 2 31 33, show 0 ≤ Λ ^ 33 by positivity]) (by linarith)

namespace Regime
variable {N β η : ℝ} {B : ℕ} (reg : Regime N B β η)
include reg

theorem rpow_le {a b : ℝ} (h : a ≤ b) : N ^ a ≤ N ^ b := rpow_le_rpow_of_exponent_le (by linarith [reg.large]) h

theorem rpow_pow (a : ℝ) (k : ℕ) : (N ^ a) ^ k = N ^ (a * k) := (rpow_mul_natCast (by linarith [reg.large]) a k).symm

theorem four_le_base : 4 ≤ N ^ β := (four_le_lg reg.large).trans reg.log_le

theorem log_le_scale : lg N ≤ N ^ η := reg.log_le.trans (reg.rpow_le reg.le)

theorem four_le_scale : 4 ≤ N ^ η := (four_le_lg reg.large).trans reg.log_le_scale

/-- A stage can predict `n ≈ 2 lg N` meetings and `k ≈ 2 / y` landings. -/
theorem exists_bounds {r T : ℕ} {y A z : ℝ} (hT : 1 ≤ T) (birthday : 40 * (T : ℝ) ^ 2 ≤ N) (low : 44 * η ≤ y) (high : y ≤ 1)
    (sparse : r * T * N ^ y ≤ N) (hA : 0 ≤ A) (narrow : A * (N ^ β) ^ 7 ≤ (N ^ η) ^ 21) (hz : 0 ≤ z) :
    ∃ n k, StageBounds N r T (3 * B) n k A (A * (N ^ β) ^ 7) ∧
      stageCost n k (20 * lg N * N ^ (η * y)) (3 * lg N) z ≤ (N ^ η) ^ 33 * (z + 3) := by
  have hN : 0 < N := by linarith [reg.large]
  have hℓ := four_le_lg reg.large
  have hb := reg.four_le_base
  have hΛ := reg.four_le_scale
  have hη : 0 < η := reg.pos.trans_le reg.le
  have hy : 0 < y := by linarith
  have log_le := reg.log_le
  have log_le' := reg.log_le_scale
  obtain ⟨n, many, few⟩ : ∃ n : ℕ, 2 * lg N ≤ n ∧ n ≤ 3 * lg N :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
  obtain ⟨k, long, short⟩ : ∃ k : ℕ, 2 ≤ k * y ∧ k * y ≤ 3 := ⟨⌈2 / y⌉₊, (div_le_iff₀ hy).1 (Nat.le_ceil _), by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / y)).le hy.le
    rw [add_mul, div_mul_cancel₀ _ hy.ne'] at this
    linarith⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have kη : k * η ≤ 1 := by linarith [mul_le_mul_of_nonneg_left low hk]
  have kβ : k * β ≤ η := by linarith [mul_le_mul_of_nonneg_left reg.le_sq hk, mul_le_mul_of_nonneg_left kη hη.le]
  have kℓ : k ≤ lg N := le_of_mul_le_mul_left (by linarith [reg.inv_le]) reg.pos
  have square : (N ^ (y / 2)) ^ 2 = N ^ y := by rw [reg.rpow_pow]; congr 1; push_cast; ring
  have half : 2 * (A * (N ^ β) ^ 7) ≤ N ^ (y / 2) :=
    calc _ ≤ (N ^ η) ^ 22 := by linarith [absorb hΛ 1 21 22, show 0 ≤ (N ^ η) ^ 21 by positivity]
      _ ≤ _ := by rw [reg.rpow_pow]; exact reg.rpow_le (by push_cast; linarith)
  refine ⟨n, k, ⟨Nat.one_le_cast.1 (by linarith : (1 : ℝ) ≤ n), Nat.one_le_cast.1 (by nlinarith only [long, high, hk] : (1 : ℝ) ≤ k),
    birthday, ?_, ?_, ?_, ?_⟩, stageCost_le hΛ (by linarith) (by linarith) (by positivity) ?_ ?_ (by linarith) hz⟩
  · -- Meetings at old edges are no likelier than equal answers.
    have : 2 * A ≤ N ^ (y / 2) := by linarith [le_mul_of_one_le_right hA (one_le_pow₀ (by linarith) : 1 ≤ (N ^ β) ^ 7)]
    calc 4 * (r * T) * A ^ 2 = r * T * (2 * A) ^ 2 := by ring
      _ ≤ r * T * (N ^ (y / 2)) ^ 2 := by gcongr
      _ ≤ N := by rwa [square]
  · -- The meetings pay for the choice of two runs.
    have : r ≤ N := ((le_mul_of_one_le_right (Nat.cast_nonneg r) (Nat.one_le_cast.2 hT)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow (by linarith [reg.large]) hy.le))).trans sparse
    calc (r : ℝ) ^ 2 ≤ N ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (2 * lg N) := by rw [two_rpow_mul_logb hN, rpow_two]
      _ ≤ 2 ^ n := (rpow_le_rpow_of_exponent_le one_le_two many).trans (rpow_natCast 2 n).le
  · -- The number of ancestors grows by at most `b⁷`.
    have hn : n ≤ 3 * N ^ β := by linarith
    have hk : k ≤ N ^ β := by linarith
    have hB : ((3 * B : ℕ) + 1 : ℝ) ≤ 4 * N ^ β := by push_cast; linarith [reg.blocks]
    have one : 1 ≤ (N ^ β) ^ 3 := one_le_pow₀ (by linarith)
    calc _ ≤ ((N ^ β) ^ 3 + 2 * (3 * N ^ β) * (N ^ β) ^ 2) * (4 * N ^ β * A) := by gcongr
      _ = A * (28 * (N ^ β) ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [absorb hb 3 4 7, show 0 ≤ (N ^ β) ^ 4 by positivity]) hA
  · -- Each landing has weight at most `N ^ (-y / 2)`, so `k` of them pay for the choice of a vertex.
    have base : r * T * (2 * (A * (N ^ β) ^ 7 / N)) * N ^ (y / 2) ≤ 1 :=
      calc _ = r * T * (2 * (A * (N ^ β) ^ 7) * N ^ (y / 2)) / N := by ring
        _ ≤ r * T * (N ^ (y / 2) * N ^ (y / 2)) / N := by gcongr
        _ ≤ 1 := by rwa [← sq, square, div_le_one hN]
    have : N ≤ (N ^ (y / 2)) ^ k := by rw [reg.rpow_pow]; exact (rpow_one N).ge.trans (reg.rpow_le (by linarith))
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    rw [mul_comm, ← mul_pow]
    exact pow_le_one₀ (by positivity) base
  · -- At most `20 Λ²` runs share a recent edge.
    exact mul_le_mul (by linarith) (reg.rpow_le (mul_le_of_le_one_right hη.le high)) (by positivity) (by linarith)
  · -- Colouring `k` runs costs at most `Λ¹⁰`, because `k y` is bounded.
    have hk : k ≤ N ^ β := by linarith
    have base : 3 * k * k * (20 * lg N * N ^ (η * y)) ≤ N ^ (β * (6 : ℕ) + η * y) :=
      calc _ ≤ 3 * N ^ β * N ^ β * (20 * N ^ β * N ^ (η * y)) := by gcongr
        _ = 60 * (N ^ β) ^ 3 * N ^ (η * y) := by ring
        _ ≤ _ := by
          rw [rpow_add hN, ← reg.rpow_pow]
          exact mul_le_mul_of_nonneg_right (by linarith [absorb hb 3 3 6, show 0 ≤ (N ^ β) ^ 3 by positivity]) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) base k).trans ?_
    rw [reg.rpow_pow, reg.rpow_pow]
    exact reg.rpow_le (by push_cast; linarith [mul_le_mul_of_nonneg_left short hη.le])

end Regime
end ShortCollisions.MD.Short
