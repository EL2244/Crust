import RigidMatrices.Claims.Batching
import RigidMatrices.Claims.Existence

/-!
# The choice of the constants

The sizes of the two tests come first, and are absolute. They say how many short claims a step needs, and so how long
the batches must be. That fixes the degree of the place `Q`, and the precisions are chosen last.
-/

noncomputable section

namespace RigidMatrices.Claims

open RankCode

variable {K : Type} [Field K]

/-- A curve with `Θ(log N)` places has a field `L` of size polynomial in `N`, while `2 ^ n` is at least `a N`. -/
theorem exists_curve {σ : CurveShape} (curves : CurvesOfShape K σ) (a : ℕ) : ∃ c D, ∀ N, 0 < N →
    ∃ (n size : ℕ) (F : NumberedField size), 0 < n ∧ n ≤ c * (N.log2 + 1) ∧ a * N ≤ 2 ^ n ∧ size ≤ (2 * N) ^ D ∧
      Nonempty (CurveLaws K σ n (Element F)) := by
  obtain ⟨C, curves⟩ := curves
  refine ⟨C * (a + 1), C * (C * (a + 1)), fun N pos => ?_⟩
  obtain ⟨n, L, _, _, many, few, small, ⟨curve⟩⟩ := curves ((a + 1) * (N.log2 + 1)) (by positivity)
  obtain ⟨F, ⟨e⟩⟩ := exists_numberedField L
  refine ⟨n, _, F, lt_of_lt_of_le (by positivity) many, few.trans_eq (mul_assoc ..).symm, ?_, ?_, curve.transport e⟩
  · calc a * N ≤ 2 ^ a * 2 ^ (N.log2 + 1) := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_log2_self.le
      _ = 2 ^ (a + (N.log2 + 1)) := (pow_add ..).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos (le_trans (Nat.le.intro (k := a * N.log2) (by ring)) many)
  · calc Fintype.card L ≤ 2 ^ (C * (C * ((a + 1) * (N.log2 + 1)))) :=
          small.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left C few))
      _ = (2 * 2 ^ N.log2) ^ (C * (C * (a + 1))) := by rw [← pow_succ', ← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.log2_self_le pos.ne')) _

variable [Fintype K]

/-- For every order `N = s ^ digits` there are valid tables with `O(log N)` places, whose matrices are `s`-sparse. -/
def Constants.HasTables (κ : Constants K) (c C : ℕ) : Prop :=
  ∀ s, 0 < s → ∃ (n : ℕ) (T : Tables K κ.format (s ^ κ.digits) n),
    0 < n ∧ n ≤ c * ((s ^ κ.digits).log2 + 1) ∧ Valid κ C T ∧ ∀ i, Sparse s (T.const i)

/-- Curves give valid tables. The list of functions has polynomial length, because `|K| ^ n ≤ |L|`. -/
theorem Constants.hasTables (κ : Constants K) (pos : 0 < κ.digits) (curves : CurvesOfShape K κ.σ) :
    ∃ c C, κ.HasTables c C := by
  obtain ⟨c, D, curves⟩ := exists_curve curves (2 + κ.grid.rows)
  refine ⟨c, (κ.length + 1) * (D + 1), fun s hs => ?_⟩
  have low : s ≤ s ^ κ.digits := Nat.le_self_pow pos.ne' s
  obtain ⟨n, size, F, some, few, many, small, ⟨curve⟩⟩ := curves (s ^ κ.digits) (by omega)
  have places := curve.card_le
  have large := many.trans ((Nat.pow_le_pow_left Fintype.one_lt_card n).trans places)
  obtain ⟨T, S, sparse, count⟩ := exists_setting curve hs (le_trans (by rw [add_mul]; omega) large)
  rw [card_element] at count places
  refine ⟨n, T, some, few, ⟨size, small.trans ?_, F, S, count.trans ?_, trivial⟩, sparse⟩
  · exact Nat.pow_le_pow_right (by omega) ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ κ.length.succ_pos))
  · calc _ ≤ 2 ^ (κ.length + 1) * (size ^ κ.length * size) :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left places _))
      _ ≤ _ := by
          rw [← pow_succ, ← mul_pow, pow_mul', pow_succ' (2 * s ^ κ.digits)]
          exact Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) small) _

/-- **There are constants for which lists of claims shrink, and for which tables exist.** -/
theorem exists_constants (curves : HasCurves K) {digits : ℕ} (pos : 0 < digits) :
    ∃ κ : Constants K, κ.digits = digits ∧ κ.Contracts ∧ ∃ c C, κ.HasTables c C := by
  obtain ⟨G, saving⟩ := Grid.exists_saving
  obtain ⟨few, curves⟩ := curves
  obtain ⟨σ, merged, steps, batch, curves⟩ := curves (few + (Fintype.card G.Slot + 1) * (few * few) + 1)
  obtain ⟨precision, enough⟩ : ∃ p, 3 ^ G.depth * σ.level + 2 * ((2 * digits + 3) * σ.full) + 2 * σ.level ≤ p :=
    ⟨_, le_rfl⟩
  let κ : Constants K := ⟨σ, G, digits, precision,
    Fintype.card K ^ precision * (σ.level + σ.slack) + (σ.mergedLevel + σ.steps * σ.full + σ.slack) + precision,
    enough, by omega, by omega, by omega⟩
  refine ⟨κ, rfl, ⟨saving, Nat.lt_of_le_of_lt ?_ batch⟩, κ.hasTables pos curves⟩
  exact Nat.add_le_add merged (Nat.mul_le_mul_left _ (Nat.mul_le_mul merged steps))

end RigidMatrices.Claims
