import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic
import ShannonKEM.Quantum.Watching.WatchedRuns
/-!
# Turning a weak measurement down

A weak measurement that detects nothing multiplies the watched part of the state by some `z`. Both
one-way-to-hiding lemmas turn `z` from 0, a full measurement, to 1, none at all. Where the paper
integrates over `z = tanh x`, we take steps of `ln 1.19` in `x`, which loses less than one percent. Two
neighboring strengths act differently only to the extent that they detect something. Once `1 - z` is
below the inverse of the number of queries, one last step leads to `z = 1`.
-/
noncomputable section
namespace ShannonKEM.KEM.Watching
open Classical Shared.Quantum

theorem two_mul_le_of_sq_le {p a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : p ^ 2 ≤ a * b) : 2 * p ≤ a + b :=
  (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (a - b)]) (add_nonneg ha hb)).2

theorem telescope {u d : ℕ → ℝ} (h : ∀ j, |u j - u (j + 1)| ≤ d j) (J : ℕ) :
    |u 0 - u J| ≤ ∑ j ∈ Finset.range J, d j := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ]; linarith [h J, abs_sub_le (u 0) (u J) (u (J + 1))]

/-- The `j`-th strength, `tanh (j ln 1.19)`. -/
def strength (j : ℕ) : ℝ := ((14161 / 10000) ^ j - 1) / ((14161 / 10000) ^ j + 1)

theorem strength_zero : strength 0 = 0 := by simp [strength]

theorem strength_mem (j : ℕ) : 0 ≤ strength j ∧ strength j ≤ 1 :=
  ⟨div_nonneg (sub_nonneg.2 (one_le_pow₀ (by norm_num))) (by positivity),
    (div_le_one (by positivity)).2 (by linarith)⟩

/-- Two steps halve the distance from 1. -/
theorem one_sub_strength (n : ℕ) : 1 - strength (2 * n) ≤ 2 / 2 ^ n := by
  have grows : (2 : ℝ) ^ n ≤ (14161 / 10000) ^ (2 * n) := by
    rw [pow_mul]; exact pow_le_pow_left₀ zero_le_two (by norm_num) n
  have pos : (0 : ℝ) < 2 ^ n := by positivity
  rw [strength]
  generalize (14161 / 10000 : ℝ) ^ (2 * n) = u at grows
  have : 0 < u + 1 := by linarith
  calc _ = 2 / (u + 1) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_two pos (by linarith)

/-- The factors `t` and `t'` differ on two amplitudes `a` and `b` by a small part of the probability that
they remove. The constants are `cosh (ln 1.19)` and half of `sinh (ln 1.19)`. -/
structure Neighbors (t t' : ℝ) : Prop where
  overlap (a b : ℝ) :
    2 * (1 - t * t') * (a * b) ≤ 24161 / 23800 * ((1 - t ^ 2) * a ^ 2 + (1 - t' ^ 2) * b ^ 2)
  gap (a b : ℝ) : (t' - t) * (a * b) ≤ 4161 / 47600 * ((1 - t ^ 2) * a ^ 2 + (1 - t' ^ 2) * b ^ 2)

theorem neighbors_strength (j : ℕ) : Neighbors (strength j) (strength (j + 1)) := by
  unfold strength
  rw [pow_succ]
  have hu : (0 : ℝ) < (14161 / 10000) ^ j := by positivity
  generalize (14161 / 10000 : ℝ) ^ j = u at hu
  constructor <;> intro a b <;> rw [← sub_nonneg]
  · calc (0 : ℝ) ≤ 24161 / 5950 * u * (a / (u + 1) - 119 / 100 * b / (u * (14161 / 10000) + 1)) ^ 2 := by
          positivity
      _ = _ := by field_simp; ring
  · calc (0 : ℝ) ≤ 4161 / 11900 * u * (a / (u + 1) - 119 / 100 * b / (u * (14161 / 10000) + 1)) ^ 2 := by
          positivity
      _ = _ := by field_simp; ring

theorem Neighbors.symm {t t' : ℝ} (h : Neighbors t t') : Neighbors t' t :=
  ⟨fun a b => by linarith [h.overlap b a], fun a b => by linarith [h.gap (-b) a]⟩

/-- Several weak measurements at once are one stronger one. -/
theorem Neighbors.pow {t t' : ℝ} (h : Neighbors t t') : ∀ n : ℕ, Neighbors (t ^ n) (t' ^ n)
  | 0 => ⟨by simp, by simp⟩
  | n + 1 => by
    have ih := h.pow n
    rw [pow_succ t, pow_succ t']
    generalize t ^ n = s, t' ^ n = s' at ih
    exact ⟨fun a b => by linarith [h.overlap a b, ih.overlap (t * a) (t' * b)],
      fun a b => by linarith [h.gap a (s' * b), ih.gap (t * a) b]⟩

/-- A layer of `n` very weak measurements is still weak. -/
theorem passing_between {In Out Q : Type} {n : ℕ} {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) (S : Bits In → Prop)
    (registers : Fin n × (In ⊕ Out) → Q) (y : Bits Q) :
    (0 ≤ passing z S registers y ∧ passing z S registers y ≤ 1) ∧
      1 - passing z S registers y ≤ n * (1 - z) := by
  have few : (hits S registers y : ℝ) ≤ n :=
    Nat.cast_le.2 (by unfold hits; exact (Finset.card_filter_le _ _).trans (by simp))
  have bernoulli := Real.one_sub_mul_le_one_sub_pow (show 1 - z ≤ 2 by linarith [hz.1]) (hits S registers y)
  rw [sub_sub_cancel] at bernoulli
  exact ⟨⟨pow_nonneg hz.1 _, pow_le_one₀ hz.1 hz.2⟩,
    by unfold passing; linarith [mul_le_mul_of_nonneg_right few (sub_nonneg.2 hz.2)]⟩

/-- A very weak measurement moves the state far less than it detects. -/
theorem faint {t e : ℝ} (h : (0 ≤ t ∧ t ≤ 1) ∧ 1 - t ≤ e) : (1 - t) ^ 2 ≤ e * (1 - t ^ 2) := by
  obtain ⟨⟨t0, t1⟩, close⟩ := h
  linarith [mul_le_mul_of_nonneg_right close (sub_nonneg.2 (pow_le_one₀ (n := 2) t0 t1)),
    mul_nonneg t0 (sq_nonneg (1 - t))]

/-! ## The setting of a one-way-to-hiding lemma -/

/-- An input, and two oracles that agree outside the set `S`. -/
structure Pair (I : QuantumInterface) (In : Type) where
  input : Bits In
  (O O' : I.Oracles)
  S : I.QuerySet
  agree : ∀ k q, ¬ S k q → O k q = O' k q

variable {I : QuantumInterface} {In : Type} (E : QuantumProgram I In Unit)

/-- How well `E` tells the two oracles apart. -/
def Pair.advantage (w : Pair I In) : ℝ := |E.accepts w.O w.input - E.accepts w.O' w.input|

/-- The probability that `E` is caught querying `S`, if either oracle is equally likely. -/
def Pair.detection (z : ℝ) (w : Pair I In) : ℝ :=
  (caught E z w.O w.S w.S w.input + caught E z w.O' w.S w.S w.input) / 2

/-- For a random pair, `E` is caught with probability at most `p`, whatever the strength. -/
def RarelyCaught (μ : Law (Pair I In)) (p : ℝ) : Prop :=
  ∀ z, 0 ≤ z ∧ z ≤ 1 → μ.ex (Pair.detection E z) ≤ p

end ShannonKEM.KEM.Watching
