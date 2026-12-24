import Shared.Probability.Basic

/-! # New tuples with random labels

The two second-moment calculations in the proof of Lemma 5.4, with the tree taken away. A set `Z` of new tuples receives
random labels `g`, and `N a` old tuples have the label `a`. -/

noncomputable section
namespace QuantumMerkle
open Finset

/-- The square of `x`, but at most `1`. The potential lies in `[0, 1]`, so no change counts for more. -/
def cappedSq (x : ℝ) : ℝ := min 1 (x ^ 2)

theorem cappedSq_nonneg (x : ℝ) : 0 ≤ cappedSq x := le_min zero_le_one (sq_nonneg x)

@[simp] theorem cappedSq_zero : cappedSq 0 = 0 := by simp [cappedSq]

theorem cappedSq_le_cappedSq {x y : ℝ} (le : |x| ≤ |y|) : cappedSq x ≤ cappedSq y := min_le_min le_rfl (sq_le_sq.2 le)

theorem cappedSq_max_sub_max_le (a b a' b' : ℝ) :
    cappedSq (max a' b' - max a b) ≤ cappedSq (a' - a) + cappedSq (b' - b) := by
  have := cappedSq_nonneg (a' - a)
  have := cappedSq_nonneg (b' - b)
  rcases le_max_iff.1 (abs_max_sub_max_le_max a' b' a b) with le | le <;> linarith [cappedSq_le_cappedSq le]

theorem cappedSq_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cappedSq (x + y) ≤ x ^ 2 + 2 * y := by
  rcases le_total (x + y) 1 with le | le
  · exact (min_le_right _ _).trans (by nlinarith)
  · exact (min_le_left _ _).trans (by nlinarith [sq_nonneg (x - 1)])

variable {ι Label : Type} [Fintype Label] [Nonempty Label]

/-- Each label is uniform, and two labels are equal with probability at most `1 / m`. -/
structure Scatters (μ : Law (ι → Label)) : Prop where
  uniform : ∀ z, (μ.map fun g => g z) = unif Label
  universal : μ.IsUniversalHash

variable {μ : Law (ι → Label)}

/-- By the Cauchy–Schwarz inequality, a sum over the new tuples has a small second moment if each term has. -/
theorem Scatters.ex_sum_sq_le (scatters : Scatters μ) (Z : Finset ι) {φ : Label → ℝ} {c : ℝ}
    (each : ((unif Label).ex fun a => φ a ^ 2) ≤ c) : (μ.ex fun g => (∑ z ∈ Z, φ (g z)) ^ 2) ≤ c * (#Z : ℝ) ^ 2 :=
  calc (μ.ex fun g => (∑ z ∈ Z, φ (g z)) ^ 2)
    _ ≤ μ.ex fun g => #Z * ∑ z ∈ Z, φ (g z) ^ 2 := μ.ex_mono fun _ => sq_sum_le_card_mul_sum_sq
    _ = #Z * ∑ z ∈ Z, (μ.map fun g => g z).ex fun a => φ a ^ 2 := by rw [Law.ex_const_mul, Law.ex_sum]; rfl
    _ ≤ #Z * ∑ _z ∈ Z, c :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => scatters.uniform z ▸ each) (Nat.cast_nonneg _)
    _ = c * (#Z : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring

variable [DecidableEq ι] [DecidableEq Label]

/-- The number of ordered pairs of distinct tuples with equal labels: the paper's `R'`. -/
def clashes (Z : Finset ι) (g : ι → Label) : ℝ := ∑ z ∈ Z, (#{z' ∈ Z.erase z | g z' = g z} : ℝ)

theorem Scatters.ex_clashes_le (scatters : Scatters μ) (Z : Finset ι) :
    μ.ex (clashes Z) ≤ (#Z : ℝ) ^ 2 / Fintype.card Label :=
  calc μ.ex (clashes Z)
    _ = ∑ z ∈ Z, ∑ z' ∈ Z.erase z, μ.pr fun g => g z' = g z := by
      unfold clashes
      simp only [Law.ex_sum, Law.ex_card_filter]
    _ ≤ ∑ z ∈ Z, ∑ _z' ∈ Z.erase z, (1 / Nat.card Label : ℝ) :=
      sum_le_sum fun z _ => sum_le_sum fun z' mem => scatters.universal z' z (ne_of_mem_erase mem)
    _ ≤ ∑ _z ∈ Z, ∑ _z' ∈ Z, (1 / Nat.card Label : ℝ) :=
      sum_le_sum fun z _ => sum_le_sum_of_subset_of_nonneg (erase_subset z Z) fun _ _ _ => by positivity
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]; ring

omit [Nonempty Label] in
/-- The new tuples increase the sum of the squared counts by `R + R'`. -/
theorem sum_sq_growth (N : Label → ℝ) (Z : Finset ι) (g : ι → Label) :
    ∑ a, (N a + #{z ∈ Z | g z = a}) ^ 2 - ∑ a, N a ^ 2 = ∑ z ∈ Z, (1 + 2 * N (g z)) + clashes Z g := by
  have same (z) (mem : z ∈ Z) :
      (1 + 2 * N (g z)) + #{z' ∈ Z.erase z | g z' = g z} = 2 * N (g z) + #{z' ∈ Z | g z' = g z} := by
    rw [filter_erase, ← card_erase_add_one (s := {z' ∈ Z | g z' = g z}) (mem_filter.2 ⟨mem, rfl⟩)]
    push_cast
    ring
  rw [clashes, ← sum_add_distrib, sum_congr rfl same, ← sum_fiberwise' Z g fun a => 2 * N a + #{z ∈ Z | g z = a},
    ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by rw [sum_const, nsmul_eq_mul]; ring

/-- **Step 2 of Lemma 5.4.** While the old tuples are within the allowance `θ m`, a new one uses about `1 / (θ m)` of it. -/
theorem Scatters.ex_growth_le (scatters : Scatters μ) (Z : Finset ι) {N : Label → ℕ} {θ : ℝ} (pos : 0 < θ)
    (small : θ ≤ 1 / 8) (within : ((unif Label).ex fun a => (N a : ℝ) ^ 2) ≤ θ) :
    (μ.ex fun g => cappedSq ((∑ a, (N a + #{z ∈ Z | g z = a} : ℝ) ^ 2 - ∑ a, (N a : ℝ) ^ 2) / (θ * Fintype.card Label))) ≤
      9 / 4 / (θ * Fintype.card Label) ^ 2 * (#Z : ℝ) ^ 2 := by
  have term : ((unif Label).ex fun a => (1 + 2 * N a : ℝ) ^ 2) ≤ 2 := by
    have each (a) : (1 + 2 * N a : ℝ) ^ 2 ≤ 1 + 8 * (N a : ℝ) ^ 2 := by
      have : (N a : ℝ) ≤ (N a : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero (N a)
      linarith
    refine (Law.ex_mono _ each).trans ?_
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
    linarith
  have old := scatters.ex_sum_sq_le Z term
  have new := scatters.ex_clashes_le Z
  have mpos : (0 : ℝ) < Fintype.card Label := by exact_mod_cast Fintype.card_pos
  generalize (Fintype.card Label : ℝ) = m, (#Z : ℝ) = Y at *
  calc _ ≤ μ.ex fun g => ((∑ z ∈ Z, (1 + 2 * N (g z) : ℝ)) / (θ * m)) ^ 2 + 2 * (clashes Z g / (θ * m)) := by
        refine μ.ex_mono fun g => ?_
        rw [sum_sq_growth, add_div]
        exact cappedSq_add_le (div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity))
          (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
    _ ≤ 2 * Y ^ 2 / (θ * m) ^ 2 + 2 * (Y ^ 2 / m / (θ * m)) := by
        simp only [Law.ex_add, div_pow, Law.ex_const_mul, Law.ex_div_const]
        gcongr
    _ = (2 + 2 * θ) / (θ * m) ^ 2 * Y ^ 2 := by field_simp
    _ ≤ _ := by gcongr; linarith

end QuantumMerkle
