import NoAdvice.Inverter.Votes
import NoAdvice.Method.Budget
import Foundations.Math.Growth
import ThreeXors.AnyPredicate.ToParities.SumOfNoisyParities

/-! # Noisy parities that are hard to predict

All the assumptions on local functions lead to this one, and it leads to the three objects. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif Filter

instance (u : ℕ) : NeZero (2 ^ u) := ⟨(Nat.two_pow_pos u).ne'⟩

/-- A practice problem with r + 1 blocks of n = 2^u bits, and about n^(1 + 1/d) samples. -/
abbrev ParityProblem (r : ℕ) (N : Type) (d u : ℕ) : Type :=
  Practice (Fin (r + 1)) N (Fin (2 ^ u * 2 ^ (u / d))) (ZMod (2 ^ u))

/-- In time polynomial in T, no algorithm finds a predictor whose correlation is above about n^(-1/d). -/
def ParitiesHard (r : ℕ) {N : Type} [Finite N] [Nonempty N] (ν : N → F2) (d : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ ⦃α : Type⦄ [HasInput α] (e : α → Unif.Tree) (u : α → ℕ), PTime e (fun a => 2 ^ u a) → WithinBudget T u →
    HardToGuess e
    (fun a => 1 / 2 ^ (u a / d)) (fun a (ω : ParityProblem r N d (u a)) => question ν ω) fun _ ω => answer ω

/-- The assumption makes some noisy parities hard to predict, at a constant noise rate below 1/2. -/
def GivesParities (Hard : (ℕ → ℕ) → Prop) : Prop :=
  ∃ (r : ℕ) (N : Type) (_ : Finite N) (_ : Nonempty N) (ν : N → F2) (d : ℕ), 0 < d ∧
    ((unif N).pr fun n => ν n = 1) < 1 / 2 ∧ ∀ T, Regime T → HardAgainst Hard T → ParitiesHard r ν d T

/-- Every power of n is eventually above log n. -/
theorem exists_linear_le_root (c : ℕ) {d : ℕ} (pos : 0 < d) : ∃ u₀, ∀ u ≥ u₀, c * (u + 1) ≤ 2 ^ (u / d) := by
  obtain ⟨j, large⟩ := eventually_atTop.1 (by growth : ∀ᶠ j : ℕ in atTop, c * (d * (j + 1)) ≤ 2 ^ j)
  exact ⟨j * d,
    fun u le => (Nat.mul_le_mul_left c (Nat.lt_mul_div_succ u pos)).trans (large _ ((Nat.le_div_iff_mul_le pos).2 le))⟩

theorem root_mul_root_le {d : ℕ} (two : 2 ≤ d) (u k : ℕ) : 2 ^ (u / d) * 2 ^ (u / d) ≤ 2 ^ (u + k) := by
  have := Nat.div_le_div_left (a := u) two two_pos
  exact (pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega))

theorem pr_die {a b : ℕ} [NeZero b] (le : a ≤ b) :
    ((unif (Fin b)).pr fun t => (if t.1 < a then (1 : F2) else 0) = 1) = a / b := by
  rw [pr_unif, Fintype.card_fin, Finset.card_filter]
  exact congrArg (fun n : ℕ => (n : ℝ) / b) (Eq.trans (Finset.sum_congr rfl fun t _ => by
    by_cases h : t.1 < a <;> simp only [h] <;> rfl) (NoisyPredicate.lf_count b a le))

theorem one_div_two_pow_le {a b : ℕ} (h : a ≤ b) : (1 / 2 ^ b : ℝ) ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)

theorem mul_one_div_two_pow_le {X x a b : ℕ} (hX : X ≤ 2 ^ x) (h : a + x ≤ b) : X * (1 / 2 ^ b : ℝ) ≤ 1 / 2 ^ a :=
  (mul_le_mul (show (X : ℝ) ≤ 2 ^ x by exact_mod_cast hX) (one_div_two_pow_le h) (by positivity)
    (by positivity)).trans_eq (by rw [pow_add]; field_simp)

end NoAdvice
