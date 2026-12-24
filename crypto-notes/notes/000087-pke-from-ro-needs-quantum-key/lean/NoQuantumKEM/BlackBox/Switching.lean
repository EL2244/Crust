import NoQuantumKEM.BlackBox.RandomPermutation
import Shared.LinearAlgebra.Sums
import Shared.Quantum.Switching

/-!
# Random permutations look like random functions

Zhandry showed that an experiment of degree `d` tells a random function on `2 ^ ℓ` points from a random permutation with
advantage `O(d³ / 2 ^ ℓ)`. These bounds add up to a geometric series, so we can switch all long lengths at once.
-/

namespace NoQuantumKEM
open Finset Function Shared.Quantum

variable {d : ℕ} {f : LengthPreserving → ℝ}

/-! ## One length -/

private theorem zhandry_bound (d ℓ : ℕ) :
    (2 / 3 * (d * (d + 1) * (2 * d + 1)) / Nat.card (BitString ℓ) : ℝ) ≤ 4 * d ^ 3 / 2 ^ ℓ := by
  rw [show (Nat.card (BitString ℓ) : ℝ) = 2 ^ ℓ by simp [Nat.card_eq_fintype_card]]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  obtain _ | d := d
  · simp
  · have nonneg : (0 : ℝ) ≤ d := d.cast_nonneg
    push_cast
    linarith [pow_nonneg nonneg 2, pow_nonneg nonneg 3]

/-- Fixing the other lengths does not raise the degree. -/
theorem ProbOfDegree.degreeIn_update (h : ProbOfDegree d f) (F : LengthPreserving) (ℓ : ℕ) :
    DegreeIn (fun g : BitString ℓ → BitString ℓ => g) d fun g => f (update F ℓ g) := by
  refine (h.degree.comp (g := update F ℓ) (m := 1) ?_).mono (mul_one d).le
  rintro ⟨length, x⟩
  obtain rfl | ne := eq_or_ne length ℓ
  · exact ⟨{x}, by simp, fun g g' same => by simpa [values] using same x (mem_singleton_self x)⟩
  · exact ⟨∅, by simp, fun g g' _ => by simp [values, update_of_ne ne]⟩

theorem ProbOfDegree.switch_one_length (h : ProbOfDegree d f) (F : LengthPreserving) (ℓ : ℕ) :
    |(uniformFunction ℓ).ex (fun g => f (update F ℓ g)) - (uniformPermutation ℓ).ex fun g => f (update F ℓ g)| ≤
      4 * d ^ 3 / 2 ^ ℓ :=
  (abs_ex_function_sub_injection_le injective_id (h.degreeIn_update F ℓ) (fun _ => h.nonneg _)
    fun _ => h.le_one _).trans (zhandry_bound d ℓ)

/-- A random function also looks like one that takes only `2 ^ r` values. -/
theorem ProbOfDegree.ex_le_of_small_range (h : ProbOfDegree d f) (F : LengthPreserving) {ℓ r : ℕ} {c : ℝ}
    (small : ∀ (index : BitString ℓ → BitString r) (value : BitString r → BitString ℓ),
      f (update F ℓ (value ∘ index)) ≤ c) :
    (uniformFunction ℓ).ex (fun g => f (update F ℓ g)) ≤ c + 4 * d ^ 3 / 2 ^ r := by
  have close := (abs_ex_smallRange_sub_iid_le (R := BitString r) (unif (BitString ℓ)) (h.degreeIn_update F ℓ)
    (fun _ => h.nonneg _) fun _ => h.le_one _).trans (zhandry_bound d r)
  rw [← unif_fun (BitString ℓ) (BitString ℓ)] at close
  have bound := (unif (BitString ℓ → BitString r)).ex_le_const fun index =>
    ((unif (BitString ℓ)).iid (BitString r)).ex_le_const (small index)
  linarith [(abs_le.1 close).1]

/-! ## All long lengths -/

/-- The hybrid argument for independent coordinates. -/
private theorem abs_ex_pi_sub_le {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} (μ ν : ∀ i, Law (α i))
    (f : (∀ i, α i) → ℝ) (ε : ι → ℝ)
    (h : ∀ i x, |(μ i).ex (fun a => f (update x i a)) - (ν i).ex fun a => f (update x i a)| ≤ ε i) :
    |(Law.pi μ).ex f - (Law.pi ν).ex f| ≤ ∑ i, ε i := by
  let hybrid (s : Finset ι) (i : ι) := if i ∈ s then μ i else ν i
  suffices ∀ s, |(Law.pi (hybrid s)).ex f - (Law.pi ν).ex f| ≤ ∑ i ∈ s, ε i by simpa [hybrid] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hybrid]
  | insert i s new earlier =>
    have before : update (hybrid s) i (ν i) = hybrid s := funext fun j => by
      obtain rfl | ne := eq_or_ne j i
      exacts [by simp [hybrid, new], update_of_ne ne _ _]
    have after : update (hybrid s) i (μ i) = hybrid (insert i s) := funext fun j => by
      obtain rfl | ne := eq_or_ne j i
      exacts [by simp [hybrid], by simp [hybrid, ne]]
    have step : |(Law.pi (update (hybrid s) i (μ i))).ex f - (Law.pi (update (hybrid s) i (ν i))).ex f| ≤ ε i := by
      rw [Law.pi_update, Law.pi_update]
      exact (Law.pi (hybrid s)).abs_ex_sub_le_const (h i)
    rw [before, after] at step
    rw [sum_insert new]
    exact (abs_sub_le _ _ _).trans (add_le_add step earlier)

private theorem onLengths_update {b : ℕ} (a : ℕ) (F : LengthPreserving) (g : OnLengthsBelow b) (ℓ : Fin b)
    (v : BitString ℓ → BitString ℓ) :
    onLengths a F (update g ℓ v) = if a ≤ ℓ.1 then update (onLengths a F g) ℓ v else onLengths a F g := by
  funext length
  obtain rfl | ne := eq_or_ne length ℓ.1
  · by_cases long : a ≤ ℓ.1 <;> simp [onLengths, long]
  · have other (h : length < b) : update g ℓ v ⟨length, h⟩ = g ⟨length, h⟩ :=
      update_of_ne (Fin.ne_of_val_ne ne) _ _
    split_ifs <;> simp [onLengths, other, ne]

/-- Random functions and random permutations on all the lengths from `a` on are `O(d³ / 2 ^ a)` apart. -/
theorem ProbOfDegree.switch_long_lengths (h : ProbOfDegree d f) (a b : ℕ) (F : LengthPreserving) :
    |(redrawLengths uniformFunction a b F).ex f - (redrawLengths uniformPermutation a b F).ex f| ≤
      8 * d ^ 3 / 2 ^ a := by
  let ε (ℓ : ℕ) : ℝ := if a ≤ ℓ then 4 * d ^ 3 / 2 ^ ℓ else 0
  refine (abs_ex_pi_sub_le (fun ℓ : Fin b => uniformFunction ℓ) (fun ℓ => uniformPermutation ℓ)
    (fun g => f (onLengths a F g)) (fun ℓ => ε ℓ) fun ℓ g => ?_).trans ?_
  · by_cases long : a ≤ ℓ.1
    · simpa only [ε, onLengths_update, ite_eq_left long] using h.switch_one_length (onLengths a F g) ℓ
    · simp [ε, onLengths_update, long]
  · calc _ = 4 * d ^ 3 * ∑ ℓ ∈ range b with a ≤ ℓ, (1 / 2 : ℝ) ^ ℓ := by
          rw [Fin.sum_univ_eq_sum_range ε, mul_sum, sum_filter]
          simp only [ε, _root_.one_div_pow, mul_one_div]
      _ ≤ 4 * d ^ 3 * (2 * (1 / 2) ^ a) := by
          gcongr
          exact Real.sum_pow_le_two_mul_pow (by norm_num) le_rfl fun _ hℓ => (mem_filter.1 hℓ).2
      _ = _ := by rw [_root_.one_div_pow]; ring

end NoQuantumKEM
