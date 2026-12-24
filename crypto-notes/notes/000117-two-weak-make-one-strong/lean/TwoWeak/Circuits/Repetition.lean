import TwoWeak.Circuits.Parallel
import TwoWeak.Circuits.Wiring
import Shared.Complexity.Circuit.Numbers
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Jensen

/-!
# Truncating an acceptance probability

Lemma 8.5. Run the distinguisher `k` times, and accept if the fraction of accepting runs reaches a random threshold between `α`
and `β`. This stretches the interval `[α, β]` of acceptance probabilities to `[0, 1]`, up to the error of the estimate.
-/

noncomputable section
namespace TwoWeak
variable {Name G : Type} {A : Access Name G} {δ α β : ℝ} {s k Q : ℕ} {p : G → ℝ}

/-- The truncation of `x` to the interval `[α, β]`. -/
def truncate (α β x : ℝ) : ℝ := min (max x α) β

namespace Repetition
open Complexity Finset

theorem abs_truncate_sub_le (α β x y : ℝ) : |truncate α β x - truncate α β y| ≤ |x - y| :=
  (abs_inf_sub_inf_le_abs _ _ β).trans (abs_max_sub_max_le_abs x y α)

/-! ## Comparing a count with a threshold takes linearly many gates -/

/-- Count each half and add. The adders grow more slowly than their number falls. -/
theorem hasCirc_count {J : Type} [Finite J] : ∀ (t : ℕ) (l : List J), l.length ≤ 2 ^ t →
    ∃ s, s + 5 * t + 10 ≤ 10 * 2 ^ t ∧ ∃ count : (J → Bool) → Fin (t + 1) → F2,
      HasCirc count s ∧ ∀ x, num (count x) = (l.map fun j => (x j).toNat).sum
  | 0, [], _ => ⟨0, le_rfl, fun _ => 0, (IsProj.const _).hasCirc, by simp [num]⟩
  | 0, [j], _ => ⟨0, le_rfl, fun x _ => F2.ofBool (x j), IsProj.hasCirc (by fun_prop), fun x => by
      simpa [num] using (by decide : ∀ b, (F2.ofBool b).val = b.toNat) (x j)⟩
  | t + 1, l, short => by
    obtain ⟨s, small, left, circuit, counts⟩ := hasCirc_count t (l.take (2 ^ t)) (List.length_take_le _ _)
    obtain ⟨s', small', right, circuit', counts'⟩ := hasCirc_count t (l.drop (2 ^ t)) (by rw [List.length_drop]; omega)
    refine ⟨_, ?_, _, (hasCirc_num_add (t + 1)).comp (circuit.prodMk circuit'), fun x => ?_⟩
    · omega
    · have := num_lt (left x)
      have := num_lt (right x)
      rw [num_bin (by dsimp only; omega), counts, counts', ← List.sum_append, ← List.map_append, List.take_append_drop]

theorem hasCirc_threshold (pos : 0 < k) {θ : ℕ} (small : θ ≤ k + 1) :
    HasCirc (fun x : Fin k → Bool => decide (θ ≤ ∑ j, (x j).toNat)) (28 * k) := by
  have above : k < 2 ^ (k.log2 + 1) := Nat.lt_log2_self
  have below : 2 ^ k.log2 ≤ k := Nat.log2_self_le pos.ne'
  obtain ⟨s, linear, count, circuit, counts⟩ := hasCirc_count (k.log2 + 1) (List.finRange k) (by simpa using above.le)
  have compare := (hasCirc_num_lt _).comp (circuit.prodMk ((IsProj.const (bin _ θ)).hasCirc (s := 0)))
  refine (compare.not.mono (by omega)).congr fun x => ?_
  rw [num_bin (by omega), counts, ← Fin.sum_univ_def, ← decide_not]
  simp only [not_lt]

/-! ## A random threshold -/

/-- An increasing function into `[0, 1]` is the distribution function of some threshold. -/
theorem exists_threshold {φ : ℕ → ℝ} (increasing : Monotone φ) (range : ∀ j, φ j ∈ Set.Icc 0 1) (k : ℕ) :
    ∃ threshold : Law (Fin (k + 2)), ∀ j ≤ k, threshold.pr (·.val ≤ j) = φ j := by
  let below : ℕ → ℝ | 0 => 0 | j + 1 => if j ≤ k then φ j else 1
  have steps : ∀ j, below j ≤ below (j + 1)
    | 0 => by simpa [below] using (range 0).1
    | j + 1 => by
      simp only [below]
      split_ifs
      exacts [increasing j.le_succ, (range j).2, by omega, le_rfl]
  refine ⟨.ofMass (fun θ => below (θ + 1) - below θ) (fun θ => sub_nonneg.2 (steps θ)) ?_, fun j le => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range fun θ => below (θ + 1) - below θ, sum_range_sub]
    simp [below]
  · have first : (Finset.range (k + 2)).filter (· ≤ j) = Finset.range (j + 1) := by ext; simp; omega
    simp only [Law.pr_eq, Law.ex_ofMass, mul_ite, mul_one, mul_zero]
    rw [Fin.sum_univ_eq_sum_range fun θ => if θ ≤ j then below (θ + 1) - below θ else 0, ← sum_filter, first, sum_range_sub]
    simp [below, le]

/-- Run the distinguisher `k` times. If `j` runs accept, accept with probability `φ j`. -/
theorem isTest_count (h : A.IsTest s Q p) (unitary : A.HasUnitaryOracles) (pos : 0 < k) {φ : ℕ → ℝ} (increasing : Monotone φ)
    (range : ∀ j, φ j ∈ Set.Icc 0 1) :
    A.IsTest (overhead * k * s) (k * Q) fun g => (Law.pi fun _ : Fin k => coin (p g)).ex fun x => φ (∑ j, (x j).toNat) := by
  obtain ⟨threshold, distribution⟩ := exists_threshold increasing range k
  have each (θ : Fin (k + 2)) := Access.IsTest.combine (fun _ : Fin k => h) unitary (hasCirc_threshold pos θ.is_le)
  refine ((Access.IsTest.ex threshold fun θ _ => each θ).mono ?_ (by simp)).congr fun g => ?_
  · have := Nat.le_mul_of_pos_right k h.size_pos
    rw [Fintype.card_fin, mul_assoc, overhead]
    omega
  · simp only [Law.pr_eq, decide_eq_true_eq] at distribution ⊢
    rw [Law.ex_comm]
    exact Law.ex_congr _ fun x => distribution _ (by simpa using sum_le_sum fun j (_ : j ∈ univ) => (x j).toNat_le)

/-! ## The error of the estimate -/

theorem ex_abs_frequency_sub_le {r : ℝ} (range : r ∈ Set.Icc 0 1) (pos : 0 < k) :
    ((Law.pi fun _ : Fin k => coin r).ex fun x => |(∑ j, (x j).toNat : ℕ) / k - r|) ≤ 1 / (2 * √k) := by
  have pos' : (0 : ℝ) < k := Nat.cast_pos.2 pos
  let runs := Law.pi fun _ : Fin k => coin r
  let frequency (x : Fin k → Bool) : ℝ := (∑ j, ((x j).toNat : ℝ)) / k
  have mean : runs.ex frequency = r := by
    rw [Law.ex_div_const, Law.ex_pi_sum _ _ fun _ (b : Bool) => (b.toNat : ℝ)]
    simp [ex_coin range.1 range.2, pos.ne']
  have one : ((coin r).variance fun b => (b.toNat : ℝ)) ≤ (1 - 0) ^ 2 / 4 :=
    Law.variance_le_of_bounded _ _ fun b _ => by cases b <;> simp
  have variance : runs.variance frequency ≤ (1 / (2 * √k)) ^ 2 := by
    rw [Law.variance_div_const, Law.variance_pi_sum _ _ fun _ (b : Bool) => (b.toNat : ℝ), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, div_pow, mul_pow, Real.sq_sqrt pos'.le]
    calc _ ≤ (k : ℝ) * ((1 - 0) ^ 2 / 4) / k ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  rw [Law.variance, mean] at variance
  simp only [Nat.cast_sum]
  exact (runs.ex_abs_le_sqrt_ex_sq _).trans (Real.sqrt_le_iff.2 ⟨by positivity, variance⟩)

end Repetition

open Repetition in
/-- **Lemma 8.5.** With `k` runs, a distinguisher accepts with a probability that, rescaled to `[α, β]`, is close to the
truncation of `p`. This holds for each oracle, and so for the paper's two distributions of oracles. -/
theorem Access.IsNearTest.exists_truncation (h : A.IsNearTest δ s Q p) (unitary : A.HasUnitaryOracles) (pos : 0 < k)
    (le : α ≤ β) : ∃ p', A.IsTest (overhead * k * s) (k * Q) p' ∧
      ∀ g, |α + (β - α) * p' g - truncate α β (p g)| ≤ 1 / (2 * √k) + s * |δ| := by
  obtain ⟨run, test, close⟩ := h
  have width := sub_nonneg.2 le
  let φ (j : ℕ) : ℝ := (truncate α β (j / k) - α) / (β - α)
  have increasing : Monotone φ := fun i j le => div_le_div_of_nonneg_right
    (sub_le_sub_right (min_le_min_right β (max_le_max_right α (by gcongr))) α) width
  have inside (x : ℝ) : α ≤ truncate α β x ∧ truncate α β x ≤ β := ⟨le_min (le_max_right _ _) le, min_le_right _ _⟩
  have stretches (j : ℕ) : α + (β - α) * φ j = truncate α β (j / k) := by
    rcases width.eq_or_lt with zero | wide
    · rw [← zero]
      linarith [(inside (j / k)).1, (inside (j / k)).2]
    · rw [mul_div_cancel₀ _ wide.ne', add_sub_cancel]
  refine ⟨_, isTest_count test unitary pos increasing fun j =>
    ⟨div_nonneg (sub_nonneg.2 (inside _).1) width, div_le_one_of_le₀ (sub_le_sub_right (inside _).2 α) width⟩, fun g => ?_⟩
  refine (abs_sub_le _ (truncate α β (run g)) _).trans (add_le_add ?_ ((abs_truncate_sub_le ..).trans (close g)))
  let runs := Law.pi fun _ : Fin k => coin (run g)
  calc _ = |runs.ex fun x => truncate α β ((∑ j, (x j).toNat : ℕ) / k) - truncate α β (run g)| := by
        simp only [← stretches, Law.ex_sub, Law.ex_add, Law.ex_const_mul, Law.ex_const, runs]
    _ ≤ runs.ex fun x => |(∑ j, (x j).toNat : ℕ) / k - run g| :=
        (runs.abs_ex_le _).trans (runs.ex_mono fun _ => abs_truncate_sub_le ..)
    _ ≤ _ := ex_abs_frequency_sub_le (test.mem_Icc unitary g) pos

end TwoWeak
