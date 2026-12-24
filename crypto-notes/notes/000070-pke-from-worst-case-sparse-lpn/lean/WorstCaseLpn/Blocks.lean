import WorstCaseLpn.Blocks.Reduction
import WorstCaseLpn.HardMatrix
import Shared.Complexity.Math.Sizes

/-! # From a hard matrix to invertible blocks (Section 7.1, and Steps 1 and 5 of Section 8.3)

Part I supposes that the equations come in invertible blocks. A worst-case matrix need not contain a single one.

* `Blocks/Packing` and `Blocks/Bases`: it does contain many disjoint bases of one subspace, and spare rows there (Lemma 7.1).
* `Blocks/Coordinates`: for the part of the secret that this subspace sees, the bases are invertible blocks.
* `Blocks/Checking` and `Blocks/Reduction`: that part is hard to find, because the spare rows would confirm it.

This file counts the rows and the gates. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

private theorem rows_suffice {T n : ℕ} (b : ℕ) (large : 3 ≤ T) (pos : n ≠ 0) : (T ^ b + 1) * T ^ n + T ≤ T ^ (n + b + 1) := by
  have one : 1 ≤ T ^ b := Nat.one_le_pow _ _ (by omega)
  have checks : T ≤ T ^ (n + b) := Nat.le_self_pow (by omega) T
  calc _ ≤ (T ^ b + T ^ b) * T ^ n + T ^ (n + b) := by gcongr
    _ = T ^ (n + b) * 3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ large

private theorem gates_suffice {T d : ℕ} (n : ℕ) (large : d + 2 ≤ T) :
    checkSize (T ^ n) T + (T ^ d + d) ≤ T ^ ((n + d + 1) * 9) := by
  have : T ≤ T ^ (n + d + 1) := Nat.le_self_pow (by omega) T
  have : T ^ n ≤ T ^ (n + d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have : T ^ d ≤ T ^ (n + d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [checkSize, pow_mul]
  generalize T ^ (n + d + 1) = M at *
  have two : 2 ≤ M := by omega
  have : d ≤ M := by omega
  monomial_bound two

private theorem errors_vanish {β : ℝ} (pos : 0 < β) :
    ∀ᶠ T : ℕ in atTop, 1 / (Nat.log 2 T : ℝ) ^ 2 + 2 * checkError β T ≤ 1 / 4 := by
  unfold checkError
  growth

/-- With more than `T ^ (b + 1)` times as many equations as unknowns, there are `T ^ b` invertible blocks whose secret is hard to
find. -/
theorem gives_blocks {P : SparseLPN} {β : ℝ} (bias : P.HasBias β) {n b : ℕ} (rows : (n + b + 1 : ℕ) < P.σ * n) :
    P.Gives fun T S => HardBlocks (T ^ n) (T ^ b) β S (1 / 4) := by
  obtain ⟨d, arranges⟩ := exists_arranges P.k (N := (· ^ n)) (B := (· ^ b)) (c := fun T => T)
    (m := fun T => (T ^ b + 1) * T ^ n + T) (by ptime) (by ptime) (by ptime) (by ptime) fun _ => le_rfl
  have pos : n ≠ 0 := fun zero => (Nat.cast_nonneg _).not_gt (rows.trans_eq (by simp [zero]))
  refine (bias.gives_hardMatrix rows).reduce ((n + d + 1) * 9) ?_
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (d + 2), errors_vanish bias.pos] with T three large error S hard
  have fewer := hard.rows (J := Fin ((T ^ b + 1) * T ^ n + T)) (by simpa using rows_suffice b three pos)
  have gates := gates_suffice n large
  obtain ⟨𝒟, invertible, secret⟩ := HardMatrix.blocks (S := S) (fewer.mono (by omega) le_rfl) (arranges T) bias.pos.le bias.le_one
  exact ⟨𝒟, invertible, secret.mono le_rfl error⟩

end WorstCaseLpn
