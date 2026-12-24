import Shared.LinearAlgebra.GrowthTactic

/-! # Examples of the tactic `growth` -/

open Filter Topology Real Asymptotics Shared

example : ∀ᶠ n : ℕ in atTop, 100 * n + 7 ≤ n ^ 2 := by growth
example (c : ℕ) : ∀ᶠ n : ℕ in atTop, c * Nat.log 2 n ^ c + c ≤ n.sqrt / 3 := by growth
example (c : ℕ) : ∃ N, ∀ n ≥ N, n ^ c + c < 2 ^ n := by growth
example (c : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ c ≤ 2 ^ (n.log2 ^ 2) := by growth
example (c : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ c ≤ n ^ Nat.log 2 (Nat.log 2 n) := by growth
example (C ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, C * log n ^ 5 ≤ (n : ℝ) ^ ε := by growth
example (C a b : ℝ) (h : a < b) : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a * logb 2 n ≤ (n : ℝ) ^ b / 4 := by growth
example (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, n + 3 * n / log n ≤ (1 + ε) * n := by growth
example (a b : ℝ) (ha : a < 1) (hb : b < 1) : ∀ᶠ n : ℕ in atTop, ((n : ℝ) ^ a + (n : ℝ) ^ b) * log n ≤ n := by growth
example (α : ℝ) (h₀ : 0 < α) (h : α < 1 / 2) : ∀ᶠ n : ℕ in atTop, 5 ≤ ⌊(n : ℝ) ^ α⌋₊ ∧ ⌈(n : ℝ) ^ α⌉₊ ^ 2 ≤ n - n / 2 := by growth
example (C ε : ℝ) (k : ℕ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, C * n ^ k * exp (-(n : ℝ) ^ ε / 8) ≤ 1 / n := by growth
example : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 3 * 2 ^ (0.9 * n : ℝ) ≤ 2 ^ n := by growth
example : ∀ᶠ n : ℕ in atTop, 5 * n * 2 ^ n ≤ n ^ 2 * 2 ^ n := by growth
example : ∀ᶠ n : ℕ in atTop, n ^ 7 * 2 ^ (n / 2) + n ≤ 2 ^ n - n := by growth
example : ∀ᶠ n : ℕ in atTop, 1 / 3 + (n : ℝ) / 2 ^ n ≤ 1 / 2 - 1 / √n := by growth
example (k : ℕ) : ∀ᶠ n : ℕ in atTop, (1 - 1 / n : ℝ) ^ (n ^ 2) ≤ 1 / n ^ k := by growth
example (k : ℕ) : ∀ᶠ n : ℕ in atTop, n * (3 / 4 : ℝ) ^ n + (1 / 2) ^ n.sqrt ≤ ((n : ℝ) ^ k)⁻¹ := by growth
example (p q : ℕ → ℕ) (hp : PolyBounded p) (hq : PolyBounded q) : ∀ᶠ n in atTop, p (q n + n) ^ 2 ≤ 2 ^ n.sqrt := by growth
example (p : ℕ → ℕ) (hp : QuasiPolyBounded p) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, (p n : ℝ) ≤ 2 ^ (n : ℝ) ^ ε := by growth
example (p : ℕ → ℕ) (hp : PolyBounded p) : ∀ᶠ n in atTop, Nat.clog 2 (p n) ^ 3 ≤ n := by growth
example (p m : ℕ → ℕ) (hp : PolylogBounded p) (hm : ∀ᶠ n in atTop, n.sqrt ≤ m n) : ∀ᶠ n in atTop, p n ≤ m n := by growth
example : ∀ᶠ n : ℕ in atTop, 100 ^ n ≤ n.factorial ∧ n.factorial ≤ 2 ^ n ^ 2 := by growth
example : ∀ᶠ n : ℕ in atTop, n * 2 ^ n ≤ 3 ^ n := by growth
example (k : ℕ) (hk : 0 < k) : Tendsto (fun n => n / (k * Nat.log 2 n)) atTop atTop := by growth
example : Tendsto (fun n : ℕ => (2 * n + log n) / (n + 1)) atTop (𝓝 2) := by growth
example (k : ℕ) : Tendsto (fun n : ℕ => (n : ℝ) ^ k * 2 ^ (-(n : ℤ))) atTop (𝓝 0) := by growth
example : (fun n : ℕ => n * log (log n)) =o[atTop] fun n : ℕ => n * log n := by growth
example : (fun n : ℕ => (3 * n ^ 2 + n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ 2 := by growth

private def blocks (n : ℕ) : ℕ := n / (Nat.log 2 n + 1)

example : ∀ᶠ n in atTop, n.sqrt ≤ blocks n ∧ 10 * blocks n ≤ n := by growth
