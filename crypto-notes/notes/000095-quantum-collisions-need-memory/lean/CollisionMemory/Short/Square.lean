import CollisionMemory.Short.Weights
import CollisionMemory.Clusters.Identities

/-!
# Completing the square

The norms that we compare are exponentials, so it is enough to compare their exponents. These concern a single cluster,
and as far as position `j` goes they are quadratic forms in three vectors. With the right parameters, the difference of
two exponents is a perfect square.
-/

noncomputable section
namespace CollisionMemory.Short
open Finset ComplexConjugate
variable {X : Type} [DecidableEq X] (θ : ℂ) (j : X)

/-- The exponent of the weighted norm with the parameters `r` and `κ`. -/
def weighted (r : ℝ) (κ : ℂ) (A' A : Finset X) : ℂ :=
  r * (miss₂ (conj θ) θ A' A - conj (miss θ A') - miss θ A + 1) + conj (κ * (miss θ A' - 1)) + κ * (miss θ A - 1)

/-- The same at all positions but `j`, which joins clusters at the real rate `p`. -/
def realAt (r : ℝ) (κ : ℂ) (p : ℝ) (A' A : Finset X) : ℂ :=
  weighted θ r κ (A'.erase j) (A.erase j) -
    (if j ∈ A' ∨ j ∈ A then (p : ℂ) else 0) * miss₂ (conj θ) θ (A'.erase j) (A.erase j)

/-- The part of the exponent that depends on one side only. -/
def side (r : ℝ) (κ : ℂ) (A : Finset X) : ℂ := (κ - r) * (miss θ A - 1) - (r / 2 : ℝ)

theorem weighted_eq (r : ℝ) (κ : ℂ) (A' A : Finset X) :
    weighted θ r κ A' A = conj (side θ r κ A') + side θ r κ A + r * miss₂ (conj θ) θ A' A := by
  simp only [weighted, side, map_sub, map_mul, map_one, Complex.conj_ofReal]
  push_cast
  ring

theorem realAt_eq (r : ℝ) (κ : ℂ) (p : ℝ) (A' A : Finset X) : realAt θ j r κ p A' A =
    conj (side θ r κ (A'.erase j)) + side θ r κ (A.erase j) +
      (if j ∉ A' ∧ j ∉ A then r else r - p : ℝ) * miss₂ (conj θ) θ (A'.erase j) (A.erase j) := by
  rw [realAt, weighted_eq]
  by_cases h : j ∈ A' ∨ j ∈ A
  · rw [ite_eq_left h, ite_eq_right (by tauto)]; push_cast; ring
  · rw [ite_eq_right h, ite_eq_left (by tauto)]; ring

theorem card_eq_erase (A : Finset X) : (A.card : ℂ) = (A.erase j).card + if j ∈ A then 1 else 0 := by
  by_cases h : j ∈ A
  · rw [ite_eq_left h, ← card_erase_add_one h, Nat.cast_succ]
  · rw [ite_eq_right h, erase_eq_of_notMem h, add_zero]

theorem miss_eq_erase (A : Finset X) : miss θ A = miss θ (A.erase j) * if j ∈ A then 1 - hit θ else 1 := by
  rw [miss, miss, card_eq_erase j A, neg_add, mul_add, Complex.exp_add, hit]
  congr 1
  split_ifs <;> simp

theorem miss₂_eq_erase (A' A : Finset X) : miss₂ (conj θ) θ A' A = miss₂ (conj θ) θ (A'.erase j) (A.erase j) *
    if j ∈ A' then if j ∈ A then 1 - conj (hit θ) - hit θ + hitNorm θ else 1 - conj (hit θ)
    else if j ∈ A then 1 - hit θ else 1 := by
  have both : A'.erase j ∩ A.erase j = (A' ∩ A).erase j := by rw [erase_inter, inter_erase, erase_idem]
  have factor : miss₂ (conj θ) θ A' A = miss₂ (conj θ) θ (A'.erase j) (A.erase j) *
      Complex.exp (conj θ * θ * (if j ∈ A' ∩ A then 1 else 0) - conj θ ^ 2 * (if j ∈ A' then 1 else 0) -
        θ ^ 2 * if j ∈ A then 1 else 0) := by
    rw [miss₂, miss₂, ← Complex.exp_add, both]
    refine congrArg Complex.exp ?_
    linear_combination conj θ * θ * card_eq_erase j (A' ∩ A) - conj θ ^ 2 * card_eq_erase j A' - θ ^ 2 * card_eq_erase j A
  rw [factor]
  congr 1
  by_cases h' : j ∈ A' <;> by_cases h : j ∈ A <;> simp [h', h, hitNorm_eq, hit, ← Complex.exp_conj]
  ring

variable [Fintype X]

theorem isGram_miss₂ : IsGram fun A' A : Finset X => miss₂ (conj θ) θ A' A :=
  ((isGram_miss₃ 0).comp fun A : Finset X => (θ, ∅, A)).congr fun A' A => congrArg Complex.exp (by simp)

/-- The inner products of combinations of the vector for missing `A` and the vacuum. -/
theorem isGram_mixture (u v : Finset X → ℂ) : IsGram fun A' A : Finset X =>
    conj (u A') * u A * miss₂ (conj θ) θ (A'.erase j) (A.erase j) + conj (u A') * v A * conj (miss θ (A'.erase j)) +
      (conj (v A') * u A * miss θ (A.erase j) + conj (v A') * v A) := by
  refine ((isGram_miss₂ θ).combination (fun A (b : Bool) => if b then u A else v A)
    fun A b => if b then A.erase j else ∅).congr fun A' A => ?_
  have left (A : Finset X) : miss₂ (conj θ) θ ∅ A = miss θ A := congrArg Complex.exp (by simp)
  have right (A : Finset X) : miss₂ (conj θ) θ A ∅ = miss (conj θ) A := congrArg Complex.exp (by simp)
  have none (α : ℂ) : miss α (∅ : Finset X) = 1 := by simp [miss]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, left, right, none, conj_miss, mul_one]

theorem isLogGram_weighted {r : ℝ} (nonneg : 0 ≤ r) (κ : ℂ) : IsLogGram (weighted (X := X) θ r κ) :=
  ⟨side θ r κ, ((isGram_miss₂ θ).smul nonneg).congr fun _ _ => by rw [weighted_eq]; ring⟩

theorem isLogGram_realAt {r p : ℝ} (nonneg : 0 ≤ p) (le : p ≤ r) (κ : ℂ) : IsLogGram (realAt θ j r κ p) := by
  have rest := (isGram_miss₂ θ).comp fun A : Finset X => A.erase j
  refine ⟨fun A => side θ r κ (A.erase j), ((rest.smul (sub_nonneg.2 le)).add
    (((IsGram.rankOne fun A : Finset X => if j ∈ A then 0 else 1).mul rest).smul nonneg)).congr fun A' A => ?_⟩
  rw [realAt_eq]
  by_cases h' : j ∈ A' <;> by_cases h : j ∈ A <;>
    simp only [h', h, not_true, not_false_iff, and_true, and_false, ite_true, ite_false, map_zero, map_one,
      Complex.ofReal_sub] <;> ring

/-- More weight makes the norm larger. -/
theorem realAt_mono {r r' : ℝ} (le : r ≤ r') (κ : ℂ) (p : ℝ) : realAt θ j r κ p ≼ realAt θ j r' κ p :=
  ((isGram_mixture θ j (fun _ => 1) fun _ => -1).smul (sub_nonneg.2 le)).congr fun _ _ => by
    simp only [realAt, weighted, map_one, map_neg, Complex.ofReal_sub]
    ring

/-- **The perfect square.** The sign of the gap decides which of the two exponents is the larger. -/
theorem perfect_square {r p : ℝ} (ne : gap θ r p ≠ 0) (κ : ℂ) : IsGram fun A' A =>
    gap θ r p * (realAt θ j (newR θ r p) (newκ θ r κ p) p A' A - weighted θ r κ A' A) + (‖drift θ κ p‖ ^ 2 : ℝ) := by
  refine (isGram_mixture θ j (fun A => (if j ∈ A then (gap θ r p : ℂ) else 0) - tilt θ r p)
    fun _ => tilt θ r p - conj (drift θ κ p)).congr fun A' A => ?_
  have ne' : (gap θ r p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ne
  have rate : (p : ℂ) = gap θ r p + r * hitNorm θ := by rw [gap]; push_cast; ring
  rw [weighted, miss₂_eq_erase θ j A' A, miss_eq_erase θ j A', miss_eq_erase θ j A, realAt, weighted, newR, newκ]
  generalize miss₂ (conj θ) θ (A'.erase j) (A.erase j) = k
  generalize miss θ (A'.erase j) = x'
  generalize miss θ (A.erase j) = x
  push_cast
  simp only [← Complex.conj_mul', tilt, drift, rate]
  by_cases h' : j ∈ A' <;> by_cases h : j ∈ A <;>
    simp only [h', h, or_true, or_false, ite_true, ite_false, map_sub, map_add, map_mul, map_div₀, map_one, map_zero,
      Complex.conj_ofReal, Complex.conj_conj] <;> field_simp <;> ring

end CollisionMemory.Short
