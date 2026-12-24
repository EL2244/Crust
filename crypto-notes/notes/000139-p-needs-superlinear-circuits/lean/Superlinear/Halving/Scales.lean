import Superlinear.Compaction
import Superlinear.Halving.Powers
import Shared.LinearAlgebra.GrowthTactic

/-! # A small power of the address length is less than the saving

The halving argument makes the same comparison twice (Section 4): once for translations, within a stage, and once for
look-ups, after many stages. After `j` steps the number of bits has been divided by `2 ^ j`, and data have to be moved
with addresses of about `2 ^ (C * j)` bits. So an overhead below a small enough power of the address length is less than
the saving. There is room for a further factor of `j`, which is what compaction charges for making many approximate
calls at once. This file makes the comparison once, for any task. -/

noncomputable section
namespace Superlinear
open Complexity Filter
variable {β : Type} [Strings β] {I : β → ℝ} {data κ κ' : ℕ}

theorem HasOverhead.mono {α : Type} [Bits α] {F : α → ℝ} (h : HasOverhead F data κ) (le : κ ≤ κ') :
    HasOverhead F data κ' :=
  fun θ θ1 => (h θ θ1).imp fun _ h => ⟨h.1.mono (by gcongr), h.2⟩

/-- What look-ups and translations have in common. One call of the task `I` handles `data` bits, and it can be done
without error with `exactly` gates for each of them. Some argument has the value 1, to fill unused places, and an
argument is not much longer than the data. -/
structure IsDataMovement (I : β → ℝ) (data exactly : ℕ) : Prop where
  idle : ∃ x, I x = 1
  bounded : ∀ x, |I x| ≤ 1
  short : len β < 4 * data
  exact : IsSignedSum I (exactly * data)

theorem IsDataMovement.mono (h : IsDataMovement I data κ) (le : κ ≤ κ') : IsDataMovement I data κ' :=
  { h with exact := h.exact.mono (Nat.mul_le_mul_right _ le) }

/-- The product of `n` calls of `I` at each site of `G` is an array sum with `κ` gates for each bit, up to an error that
is exponentially small in the bits of *all* calls. This is asked only if there are many more calls than sites. -/
def HasOverheadInBulk (I : β → ℝ) (data κ : ℕ) : Prop :=
  ∃ c, ∀ (G J : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] (n : ℕ),
    Fintype.card J ≤ n → 2 ^ c * Fintype.card G ≤ n →
    ProductWithin G J I (κ * (data * n)) (1 / 2 ^ (data * n * Fintype.card G))

/-- Compaction takes `T` rounds to thin out the calls until the rest can be done exactly. -/
theorem HasOverhead.in_bulk [Fintype β] [AddCommGroup β] [LinearBits β] {T : ℕ} (cheap : HasOverhead I data κ)
    (task : IsDataMovement I data (2 ^ T)) (cost : compactionCost * (κ + 1) * (T + 1) ≤ κ') :
    HasOverheadInBulk I data κ' := by
  obtain ⟨idle, neutral⟩ := task.idle
  exact ⟨T, fun G J _ _ _ _ _ n few many =>
    (productWithin_of_overhead neutral task.bounded (cheap.mono κ.le_succ) κ.succ_pos task.short task.exact few
      many).mono (Nat.mul_le_mul_right _ cost) le_rfl⟩

/-- `j` steps, each of which multiplies the address length by `2 ^ C`, lead to the address length `p`. Their number is
large compared with the constant `E`. -/
structure StepsTo (p C E j : ℕ) : Prop where
  low : 2 ^ (C * j) ≤ p
  high : p < 2 ^ (C * (j + 1))
  many : E < j
  slack : E * j ≤ 2 ^ j

/-- An overhead `κ ≤ p ^ (1 / 2C)` is at most about the square root of the saving `2 ^ j`. -/
theorem exists_number_of_steps {C : ℕ} (C0 : 0 < C) (E : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∃ j, StepsTo p C E j ∧ ∀ κ, κ ^ (2 * C) ≤ p → E * (κ + 1) * (j + 1) ≤ 2 ^ j := by
  obtain ⟨j₀, large⟩ : ∃ j₀ : ℕ, ∀ j ≥ j₀, 8 * (j * (j + 1)) ^ 2 ≤ 2 ^ j := by growth
  filter_upwards [eventually_ge_atTop (2 ^ ((j₀ + E + 1) * C))] with p hp
  have p0 : p ≠ 0 := ((Nat.two_pow_pos _).trans_le hp).ne'
  obtain ⟨j, many, low, high⟩ : ∃ j, j₀ + E + 1 ≤ j ∧ 2 ^ (C * j) ≤ p ∧ p < 2 ^ (C * (j + 1)) :=
    ⟨p.log2 / C, (Nat.le_div_iff_mul_le C0).2 ((Nat.le_log2 p0).2 hp), (Nat.le_log2 p0).1 (Nat.mul_div_le _ _),
      (Nat.log2_lt p0).1 (Nat.lt_mul_div_succ _ C0)⟩
  have compare (κ : ℕ) (small : κ ^ (2 * C) ≤ p) : E * (κ + 1) * (j + 1) ≤ 2 ^ j := by
    have square : κ ^ 2 ≤ 2 ^ (j + 1) :=
      (Nat.pow_le_pow_iff_left C0.ne').1 (by rw [← pow_mul, ← pow_mul, Nat.mul_comm (j + 1)]; omega)
    have next : (κ + 1) ^ 2 ≤ 8 * 2 ^ j := by
      rw [pow_succ 2] at square
      linarith [Nat.le_self_pow (by omega : 2 ≠ 0) κ, Nat.one_le_two_pow (n := j)]
    refine (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).1 ?_
    calc (E * (κ + 1) * (j + 1)) ^ 2 = (E * (j + 1)) ^ 2 * (κ + 1) ^ 2 := by ring
      _ ≤ (j * (j + 1)) ^ 2 * (8 * 2 ^ j) := by gcongr; omega
      _ = 8 * (j * (j + 1)) ^ 2 * 2 ^ j := by ring
      _ ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ (large j (by omega))
      _ = (2 ^ j) ^ 2 := by ring
  have slack : E * j ≤ 2 ^ j := by
    linarith [compare 1 (by rw [one_pow]; omega), Nat.zero_le (E * j), E.zero_le]
  exact ⟨j, ⟨low, high, by omega, slack⟩, compare⟩

/-- **The comparison.** Let a task with address length `p` have an exact solution whose overhead is polynomial in `p`,
and an approximate one whose overhead is a small enough power of `p`. Then its overhead in bulk is less than the saving
`2 ^ j`, by any given factor `2 ^ E`. -/
theorem overhead_below_saving {C : ℕ} (C0 : 0 < C) (E degree : ℕ) : ∀ᶠ p : ℕ in atTop, ∃ j, StepsTo p C E j ∧
    ∀ {β : Type} [Strings β] [Fintype β] [AddCommGroup β] [LinearBits β] {I : β → ℝ} {data κ : ℕ},
      IsDataMovement I data ((2 * p) ^ degree) → HasOverhead I data κ → κ ^ (2 * C) ≤ p →
      HasOverheadInBulk I data (2 ^ (j - E)) := by
  obtain ⟨E', atLeast, rounds⟩ : ∃ E', E ≤ E' ∧ 2 ^ E * compactionCost * ((C + 1) * degree + 1) ≤ E' :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  filter_upwards [exists_number_of_steps C0 E'] with p ⟨j, ⟨low, high, many, slack⟩, compare⟩
  refine ⟨j, ⟨low, high, by omega, (Nat.mul_le_mul_right j atLeast).trans slack⟩, ?_⟩
  intro β _ _ _ _ I data κ task cheap small
  -- The exact overhead is `2 ^ O(j)`, so compaction has `O(j)` rounds.
  have exactly : (2 * p) ^ degree ≤ 2 ^ ((C + 1) * (j + 1) * degree) := by
    have : 2 * 2 ^ (C * (j + 1)) ≤ 2 ^ ((C + 1) * (j + 1)) := by rw [← Nat.pow_succ', Nat.add_mul]; exact two_pow_le
    rw [pow_mul 2 _ degree]
    exact Nat.pow_le_pow_left (by omega) _
  refine cheap.in_bulk (task.mono exactly) (Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos E))
  calc _ ≤ 2 ^ E * (compactionCost * (κ + 1) * ((C + 1) * (j + 1) * degree + (j + 1))) := by gcongr; omega
    _ = 2 ^ E * compactionCost * ((C + 1) * degree + 1) * (κ + 1) * (j + 1) := by ring
    _ ≤ E' * (κ + 1) * (j + 1) := by gcongr
    _ ≤ 2 ^ j := compare κ small
    _ ≤ 2 ^ E * 2 ^ (j - E) := by compare_exponents

end Superlinear
