import RandomWiring.Algorithms
import RandomWiring.RandomMatrix.Assumption
import RandomWiring.RandomMatrix.KeyedFormula
import RandomWiring.RandomMatrix.LostShares
import RandomWiring.RandomMatrix.Tournament
import Shared.LinearAlgebra.GrowthTactic

/-!
# If the cipher with a random matrix hides its key, then neither algorithm exists

Section 17.5. The two attacks are ready, and each proof here only has to pick a block length that suits the algorithm.
-/

namespace RandomWiring.RandomMatrix
open Complexity Cryptography Filter

variable {F : Type} [Words F] {S : Equiv.Perm F} {c C : ℕ}

/-- A natural property on `μ` bits would break the cipher whose columns have `μ ^ 3` words. -/
theorem no_natural_properties (differ : MovesDiffer S) (hard : HardAtAllScales S c C) : ¬NaturalPropertiesExist := by
  intro natural
  obtain ⟨x₀, hard⟩ := hard
  have room (k N μ₀ : ℕ) : ∀ᶠ μ : ℕ in atTop,
      μ₀ ≤ μ ∧ μ * 40 ≤ μ ^ 3 ∧ μ ^ k * N ≤ 2 ^ μ ∧ 2 * (μ + 1) ^ 2 + μ * 12 < μ ^ 3 := by growth
  obtain ⟨μ, ⟨test, small, accepts, rejects⟩, large, size, few, wide⟩ :=
    ((natural ((c + 4) * (2 * (3 * C + 2)) + (4 * width F + 4))).and_eventually
      (room (3 * C) (Fintype.card F ^ 2) (x₀ + (Fintype.card F ^ 2 + width F + 4)))).exists
  obtain ⟨h, a, G, h_pos, columns, short, shallow, -, resists⟩ := hard (μ ^ 3) (by omega)
  rw [← pow_mul] at short
  -- The logarithms of `μ` and of the block length are at most `t = O(log μ)`.
  have bound : μ ^ (3 * C + 2) ≤ 2 ^ (2 * (3 * C + 2) * Nat.log 2 μ) :=
    pow_le_two_pow_mul_log le_rfl (Nat.le_log_of_pow_le one_lt_two (by omega))
  rw [add_mul _ (4 * width F + 4), mul_assoc (c + 4)] at rejects
  generalize 2 * (3 * C + 2) * Nat.log 2 μ = t at bound rejects
  have μ_lt : μ < 2 ^ t := ((pow_one μ).ge.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))).trans_le bound
  have block : len (Block F a h) ≤ 2 ^ t := (short.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans bound
  have column : a * width F ≤ 2 ^ t := (Nat.le_mul_of_pos_left _ h_pos).trans (len_block.ge.trans block)
  have later (k i) : HasDepth (c * t) fun x => bit i (G k x) :=
    (shallow natural k i).mono (Nat.mul_le_mul_left c ((Nat.log_mono_right block).trans (Nat.log_pow one_lt_two t).le))
  refine resists ((broken_of_natural_property differ ⟨test, small, accepts, fun f depth => rejects f (depth.mono ?_)⟩
    (fun α k => depth_encrypt α column (later k)) μ_lt block (by omega) ((Nat.mul_le_mul_right _ short).trans few)
    (wide.trans_le columns)).mono ((pow_mul ..).ge.trans (Nat.pow_le_pow_right Nat.two_pos size)))
  rw [add_mul c 4 t]
  omega

/-- A solver of size `2 ^ (μ / 5)`, for a length above some power of `μ`, would break a cipher of size polynomial in
`μ`. -/
theorem no_solver (two_le : 2 ≤ width F) (differ : MovesDiffer S) (hard : HardAtAllScales S c C) :
    ∃ k, ∀ᶠ μ in atTop, ∀ l Z, μ ^ k ≤ l → l ≤ Z → Z ^ 5 ≤ 2 ^ μ → ¬HintSolved l Z := by
  obtain ⟨d, formulas⟩ := pseudorandom_formulas (no_natural_properties differ hard) 2
  obtain ⟨x₀, hard⟩ := hard
  obtain ⟨T₀, room⟩ : ∃ T₀, ∀ T ≥ T₀, T ^ (2 * C) * 8 ≤ 2 ^ T ∧ T + 2 * Fintype.card F ^ 2 * T ≤ T ^ 2 / 2 := by
    generalize 2 * C = k, 2 * Fintype.card F ^ 2 = N
    growth
  refine ⟨(d + 2) * (2 * (C * (c + 1))) * 9 * 5, ?_⟩
  filter_upwards [formulas, eventually_ge_atTop (x₀ + T₀ + Fintype.card F + width F + 32)] with μ formulas large
  intro l Z long l_le points solved
  -- The pseudorandom formula has keys of `T` bits. Take the cipher whose columns have `T ^ 2` words.
  obtain ⟨Φ⟩ := nonempty_keyedFormula (T := μ ^ (d + 2)) formulas <| by
    rw [pow_add, pow_mul']
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) d)
      (by nlinarith [show 32 ≤ μ by omega])
  have μ_le : μ ≤ μ ^ (d + 2) := Nat.le_self_pow (by omega) μ
  simp only [pow_mul] at long
  generalize μ ^ (d + 2) = T at Φ μ_le long
  have T_le : T * 4 ≤ T ^ 2 := by nlinarith [show 4 ≤ T by omega]
  obtain ⟨h, a, G, h_pos, columns, short, -, invert, resists⟩ := hard (T ^ 2) (by omega)
  have block : len (Block F a h) ≤ ((T ^ 2) ^ C) ^ (c + 1) := short.trans (Nat.le_self_pow (by omega) _)
  have h_le : h ≤ len (Block F a h) := (Nat.le_mul_of_pos_right h (Nat.mul_pos (by omega) width_pos)).trans len_block.ge
  have a_le : a ≤ len (Block F a h) :=
    ((Nat.le_mul_of_pos_right a width_pos).trans (Nat.le_mul_of_pos_left _ h_pos)).trans len_block.ge
  have wide : h * 2 ^ (2 * Fintype.card F ^ 2 * T) * 8 ≤ 2 ^ (a / 2) := by
    obtain ⟨few, long⟩ := room T (by omega)
    rw [pow_mul] at few
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (by omega : h * 8 ≤ 2 ^ T)).trans
      ((pow_add ..).ge.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  refine resists ((broken_of_solver differ two_le Φ solved
    (HasCirc.mono invert ((Nat.pow_le_pow_left short c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c 1))))
    (by omega) wide long l_le points (by omega)).mono ?_)
  calc Z ^ 16 = (Z ^ 4) ^ 4 := by rw [← pow_mul]
    _ ≤ (2 ^ μ) ^ 4 := Nat.pow_le_pow_left (le_trans (by cases Z <;> simp [Nat.pow_le_pow_right]) points) 4
    _ ≤ 2 ^ T ^ 2 := (pow_mul ..).ge.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- Hence only finitely many numbers are `γ`-easy. -/
theorem eventually_not_easy (two_le : 2 ≤ width F) (differ : MovesDiffer S) (hard : HardAtAllScales S c C) (γ : ℕ) :
    ∀ᶠ y in atTop, ¬Easy γ y := by
  obtain ⟨k, none⟩ := no_solver two_le differ hard
  obtain ⟨μ₀, none⟩ := eventually_atTop.1 none
  have room (j N : ℕ) : ∀ᶠ y : ℕ in atTop, y ^ j * N ≤ 2 ^ y := by growth
  filter_upwards [room ((γ + 1) * k) (5 ^ k), eventually_gt_atTop μ₀] with y long large easy
  have y_le : y ≤ y ^ (γ + 1) := Nat.le_self_pow (by omega) y
  exact none (y ^ (γ + 1) * 5) (by omega) (2 ^ y) (2 ^ y ^ (γ + 1)) (by rwa [mul_pow, ← pow_mul])
    (Nat.pow_le_pow_right Nat.two_pos y_le) (pow_mul ..).ge
    (HintSolved.mono easy (by positivity)
      (Nat.pow_le_pow_right Nat.two_pos (Nat.pow_le_pow_right (by omega) γ.le_succ)))

end RandomWiring.RandomMatrix
