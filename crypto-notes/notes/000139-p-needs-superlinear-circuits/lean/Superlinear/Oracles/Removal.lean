import Superlinear.Oracles.Compaction

/-! # A cheap approximation is as good as an oracle (Lemma 19.2)

Suppose that a kernel `F` has a cheap approximation `R`, and an exact program that is `2 ^ r` times as expensive.
Compaction halves the number of calls of `F`, and after `r` such steps we can afford the exact program for the rest. So
calls of `F` can be pooled at the price of `R`.

In the paper the costs of the steps form a geometric series. Here each step pools its calls of `R` separately, at the
full accuracy, so all steps cost alike and we lose a factor `O(r)`. This does no harm, since `r` will be `O(log L)`.

A step with `m` slots uses a selection of size `2 ^ 18 * m`. The other powers of two in this file are multiples of that
constant, and nothing depends on their values. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
variable {α β : Type} [Strings α] [Strings β] {F R : α → β → ℝ} {H c e r t s accuracy scale : ℕ}

/-- One compaction step from `2 * m` calls to `m` slots, which is right for up to `t` differences. It uses up
`2 ^ 21 * m` bits of accuracy. -/
theorem Simulates.halve {Λ : Type} [Fintype Λ] {m s' E : ℕ} (near : NearOracle R F e) (items : Fintype.card Λ ≤ 2 * m)
    (pos : 0 < t) (few : sparsity * t ≤ m) (room : E + 2 ^ 21 * m ≤ accuracy) (accurate : accuracy ≤ e * t)
    (approximate : Simulates R Λ s accuracy) (exact : Simulates F (Fin m) s' (E + 2 ^ 21 * m)) :
    Simulates F Λ (s + s' + 7 * E + 2 ^ 23 * (m * (len α + len β + 1))) E := by
  have four : 4 ≤ m := by unfold sparsity at few; omega
  obtain ⟨S⟩ := Selection.exists_halving items four few
  have loss : E + 5 * (2 ^ 18 * m) + 4 ≤ E + 2 ^ 21 * m := by omega
  refine (Simulates.compact S near (items := by omega) (accurate := by omega)
    (approximate.mono le_rfl (loss.trans room)) (exact.mono le_rfl loss)).mono ?_ le_rfl
  linarith [Nat.zero_le (m * (len α + len β))]

/-- After `i` steps, `2 ^ i * n` calls of `F` have become `n` calls. Here `s` gates simulate the calls of `R` in one
step, or the last `n` calls of `F`, and all calls together have at most `data` bits. The losses of accuracy form a
geometric series. -/
theorem Simulates.halve_repeatedly {n data : ℕ} (near : NearOracle R F e) (pos : 0 < t) (few : sparsity * t ≤ n)
    (accurate : accuracy ≤ e * t) (short : 2 ^ r * n * (len α + len β + 1) ≤ data)
    (approximate : ∀ (Λ : Type) [Fintype Λ], Fintype.card Λ ≤ 2 ^ r * n → Simulates R Λ s accuracy)
    (exact : ∀ (Λ : Type) [Fintype Λ], Fintype.card Λ ≤ n → Simulates F Λ s accuracy) :
    ∀ i ≤ r, ∀ (Λ : Type) [Fintype Λ] (E : ℕ), Fintype.card Λ ≤ 2 ^ i * n → E + 2 ^ 21 * (2 ^ i * n) ≤ accuracy →
      Simulates F Λ ((i + 1) * (s + 7 * accuracy + 2 ^ 22 * data)) E := by
  intro i
  induction i with intro steps Λ _ E items room
  | zero => exact (exact Λ (by omega)).mono (by omega) (by omega)
  | succ i ih =>
    have longer : n ≤ 2 ^ i * n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
    have shorter : 2 ^ (i + 1) * n ≤ 2 ^ r * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_right two_pos steps)
    rw [Nat.pow_succ' (n := i), Nat.mul_assoc 2] at items room shorter
    generalize 2 ^ i * n = m at ih items room longer shorter
    have slots := ih (by omega) (Fin m) (E + 2 ^ 21 * m) (by simp) (by omega)
    have step := Simulates.halve near items pos (few.trans longer) (room := by omega) accurate
      (approximate Λ (items.trans shorter)) slots
    exact step.mono (by linarith [Nat.mul_le_mul_right (len α + len β + 1) shorter]) le_rfl

/-- Between a number and its double there is a multiple of any smaller unit. -/
theorem exists_multiple_upto_double {unit total : ℕ} (pos : 0 < unit) (le : unit ≤ total) :
    ∃ t > 0, total ≤ unit * t ∧ unit * t ≤ 2 * total :=
  ⟨total / unit + 1, Nat.succ_pos _, (Nat.lt_mul_div_succ _ pos).le, by linarith [Nat.mul_div_le total unit]⟩

/-- **Lemma 19.2.** Suppose that calls of the approximation `R` can be pooled at the price `c`, and calls of `F` at the
price `2 ^ r * c`. Then calls of `F` can be pooled at the price `c`, with `O(r)` times as many gates.

The price must cover a guessed bit and the bits of a call. The last hypothesis is the paper's (Number of steps): the
approximation is so good that a term is negligible once it has a difference at one call in `2 ^ r * sparsity`. -/
theorem Pooled.of_approximation (near : NearOracle R F e) (approximate : Pooled R c H scale)
    (exact : Pooled F (2 ^ r * c) H scale) (pos : 0 < H) (scaled : H ≤ scale) (price : H ≤ c)
    (short : len α + len β + 1 ≤ c) (accurate : 2 ^ 23 * (2 ^ r * sparsity * c) ≤ H * e) :
    Pooled F c H ((r + 1) * (2 ^ 27 * scale)) := by
  obtain ⟨E₁, approximate⟩ := approximate
  obtain ⟨E₂, exact⟩ := exact
  refine ⟨E₁ + E₂ + 2 ^ r * sparsity * c, fun E large Λ _ budget => ?_⟩
  -- Choose `t` so that `2 ^ r * (sparsity * t)` calls cost between one and two budgets.
  have unit : 0 < 2 ^ r * sparsity * c := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos r) sparsity_pos) (by omega)
  have more : E ≤ H * E := Nat.le_mul_of_pos_left _ pos
  obtain ⟨t, t0, enough, paid⟩ := exists_multiple_upto_double unit (by omega : _ ≤ H * E)
  have items : Fintype.card Λ ≤ 2 ^ r * (sparsity * t) :=
    Nat.le_of_mul_le_mul_right (c := c) (by linarith only [budget, enough]) (by omega)
  have data : 2 ^ r * (sparsity * t) * (len α + len β + 1) ≤ 2 * (scale * E) := by
    linarith only [paid, Nat.mul_le_mul_left (2 ^ r * (sparsity * t)) short, Nat.mul_le_mul_right E scaled]
  -- Work with `2 ^ 23 * E` bits of accuracy. A product of `t` differences has that many, and the steps leave `E`.
  have differences : 2 ^ 23 * E ≤ e * t :=
    Nat.le_of_mul_le_mul_left (by linarith only [enough, Nat.mul_le_mul_right t accurate]) pos
  have calls : 2 ^ r * (sparsity * t) ≤ 2 * E :=
    Nat.le_of_mul_le_mul_right (c := c) (by linarith only [paid, Nat.mul_le_mul_right E price]) (by omega)
  -- At this accuracy we can pool the calls of `R` in each step, and the calls of `F` that are left at the end.
  have eachStep (Λ : Type) [Fintype Λ] (few : Fintype.card Λ ≤ 2 ^ r * (sparsity * t)) :=
    approximate (2 ^ 23 * E) (by omega) Λ (by linarith only [paid, more, Nat.mul_le_mul_right c few])
  have atTheEnd (Λ : Type) [Fintype Λ] (few : Fintype.card Λ ≤ sparsity * t) :=
    exact (2 ^ 23 * E) (by omega) Λ (by linarith only [paid, more, Nat.mul_le_mul_right (2 ^ r * c) few])
  have all := Simulates.halve_repeatedly near t0 le_rfl differences data eachStep atTheEnd r le_rfl Λ E items (by omega)
  refine all.mono ?_ le_rfl
  linarith only [Nat.mul_le_mul_left ((r + 1) * E) (by omega : 1 ≤ scale), Nat.zero_le (r * E)]

end Superlinear.Recursion
