import LossyFunctions.Meter.Buses
import Shared.Complexity.Bits.Binary
import Shared.Cryptography.Definitions.Attackers

/-!
# Classes and histograms

A value with `N` preimages is put in a random class `(a, j)`, where `a` is a power of two between `N / 4` and `N`, and
`j` is a binomial number of buses. Two similar numbers can share the same `a`, and then they nearly always get the same
class. This is Step 1 in the proof of Theorem 9.7.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Finset

/-- A class is given by an exponent and a number of buses, each written with `e` bits. -/
abbrev Class (e : ℕ) : Type := Str e × Str e

variable {e r N N' : ℕ}

/-- The number `a` of preimages that goes with an exponent: 0, 1, 2, 4, … -/
def roundSize (k : Str e) : ℕ := 2 ^ num k / 2

/-- `κ` is a distribution of the class that suits a value with `N` preimages. -/
def IsClassLaw (m N : ℕ) (κ : Law (Class e)) : Prop :=
  ∃ k, (roundSize k ≤ N ∧ N ≤ 4 * roundSize k) ∧ κ = (binomial m (roundSize k / N)).map fun j => (k, bin e j)

theorem IsClassLaw.roundSize_le {m : ℕ} {κ : Law (Class e)} (h : IsClassLaw m N κ) {c : Class e} (hc : c ∈ κ.support) :
    roundSize c.1 ≤ N := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨j, -, rfl⟩ := Law.mem_support_map.1 hc
  exact hk.1

theorem exists_roundSize (room : r + 1 < 2 ^ e) (le : N ≤ 2 ^ r) :
    ∃ k : Str e, roundSize k ≤ N ∧ N ≤ 2 * roundSize k := by
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · exact ⟨bin e 0, by simp [roundSize, num_bin_eq_mod]⟩
  have below := Nat.pow_log_le_self 2 pos.ne'
  have above := Nat.lt_pow_succ_log_self (b := 2) (by omega) N
  have : Nat.log 2 N ≤ r := (Nat.pow_le_pow_iff_right (by omega)).1 (below.trans le)
  refine ⟨bin e (Nat.log 2 N + 1), ?_⟩
  rw [Nat.pow_succ] at above
  rw [roundSize, num_bin (by omega), Nat.pow_succ]
  omega

/-- What one value adds to the distance between two histograms. -/
def discord (c : Class e × Class e) : ℕ := if c.1 = c.2 then 0 else roundSize c.1.1 + roundSize c.2.1

/-- **Similar numbers get the same class.** -/
theorem exists_class_coupling (m : ℕ) (room : r + 1 < 2 ^ e) (le : N ≤ 2 ^ r) (le' : N' ≤ 2 ^ r) :
    ∃ π : Law (Class e × Class e), IsClassLaw m N (π.map Prod.fst) ∧ IsClassLaw m N' (π.map Prod.snd) ∧
      (π.ex fun c => discord c) ≤ (2 * m + 3) * |(N : ℝ) - N'| := by
  have gap := abs_nonneg ((N : ℝ) - N')
  by_cases similar : 0 < N ∧ N ≤ 2 * N' ∧ N' ≤ 2 * N
  · obtain ⟨k, below, above⟩ := exists_roundSize (N := min N N') room (by omega)
    obtain ⟨π, ⟨left, right⟩, differ⟩ :=
      exists_optimal_coupling (binomial m (roundSize k / N)) (binomial m (roundSize k / N'))
    refine ⟨π.map fun j => ((k, bin e j.1), (k, bin e j.2)), ⟨k, by omega, by rw [← left]; rfl⟩,
      ⟨k, by omega, by rw [← right]; rfl⟩, ?_⟩
    have pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have pos' : (0 : ℝ) < N' := Nat.cast_pos.2 (by omega)
    have one : (roundSize k / N : ℝ) ≤ 1 := (div_le_one pos).2 (Nat.cast_le.2 (by omega))
    have one' : (roundSize k / N' : ℝ) ≤ 1 := (div_le_one pos').2 (Nat.cast_le.2 (by omega))
    have near : roundSize k * |(roundSize k / N : ℝ) - roundSize k / N'| ≤ |(N : ℝ) - N'| := calc
      _ = |(roundSize k : ℝ) * (roundSize k / N' - roundSize k / N)| := by rw [abs_mul, Nat.abs_cast, abs_sub_comm]
      _ = |(roundSize k / N * (roundSize k / N') : ℝ) * (N - N')| := congrArg _ (by field_simp)
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left gap (mul_le_one₀ one (by positivity) one')
    calc _ ≤ 2 * roundSize k * π.pr fun j => j.1 ≠ j.2 := by
          rw [Law.pr_eq, ← Law.ex_const_mul, Law.ex_map]
          refine Law.ex_mono _ fun j => ?_
          by_cases same : j.1 = j.2
          · simp [discord, same]
          · rw [ite_eq_left same, discord]
            split_ifs <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) (roundSize k)]
      _ ≤ 2 * roundSize k * (m * |(roundSize k / N : ℝ) - roundSize k / N'|) := mul_le_mul_of_nonneg_left
          (differ.le.trans (close_binomial (by positivity) one (by positivity) one' m).statDist_le) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left near (Nat.cast_nonneg (α := ℝ) m)]
  · obtain ⟨k, below, above⟩ := exists_roundSize room le
    obtain ⟨k', below', above'⟩ := exists_roundSize room le'
    obtain ⟨κ, law⟩ : ∃ κ : Law (Class e), IsClassLaw m N κ := ⟨_, k, by omega, rfl⟩
    obtain ⟨κ', law'⟩ : ∃ κ : Law (Class e), IsClassLaw m N' κ := ⟨_, k', by omega, rfl⟩
    refine ⟨κ.prod κ', by rwa [Law.prod_map_fst], by rwa [Law.prod_map_snd], Law.ex_le_const_support _ fun c hc => ?_⟩
    have := law.roundSize_le (Law.mem_support_prod.1 hc).1
    have := law'.roundSize_le (Law.mem_support_prod.1 hc).2
    have far : discord c + 3 * N ≤ 3 * N' ∨ discord c + 3 * N' ≤ 3 * N := by rw [discord]; split_ifs <;> omega
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) gap
    rify at far
    rcases far with far | far <;> linarith [le_abs_self ((N : ℝ) - N'), neg_abs_le ((N : ℝ) - N')]

/-! ## Histograms -/

variable {V : Type}

/-- The number of values from `S` in each class. -/
def histogram (S : Finset V) (σ : V → Class e) (c : Class e) : ℕ := ∑ y ∈ S, if σ y = c then 1 else 0

theorem histogram_le_card [Fintype V] (S : Finset V) (σ : V → Class e) (c : Class e) :
    histogram S σ c ≤ Fintype.card V := by
  rw [histogram, ← card_filter]
  exact card_le_univ _

theorem histogram_mul_le (S : Finset V) {σ : V → Class e} {N : V → ℕ} (h : ∀ y, roundSize (σ y).1 ≤ N y) (c : Class e) :
    histogram S σ c * roundSize c.1 ≤ ∑ y ∈ S, N y := by
  rw [histogram, sum_mul]
  refine sum_le_sum fun y _ => ?_
  split_ifs with same
  · simpa [← same] using h y
  · simp

theorem histogram_sub_le (S : Finset V) {σ σ' : V → Class e} {d : V → ℕ} (h : ∀ y, σ y ≠ σ' y → roundSize (σ y).1 ≤ d y)
    (c : Class e) : (histogram S σ c - histogram S σ' c) * roundSize c.1 ≤ ∑ y ∈ S, d y := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add, histogram, histogram, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  split_ifs with same same' <;> try simp
  subst same
  exact h y (Ne.symm same')

end LossyFunctions.Meter
