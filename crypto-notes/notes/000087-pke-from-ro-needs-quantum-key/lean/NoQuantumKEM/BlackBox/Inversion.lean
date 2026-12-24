import NoQuantumKEM.BlackBox.BorelCantelli
import NoQuantumKEM.BlackBox.Switching
import Shared.Cryptography.Asymptotics

/-!
# A random permutation is one-way

We prove this for every inverter of low degree, by Zhandry's method alone. The inverter cannot tell a random permutation
of `κ` bits from a random function, nor that from a function with only `2 ^ (κ / 2)` values. Under such a function
almost no string has a preimage at all.
-/

noncomputable section
namespace NoQuantumKEM
open Filter Function Shared Shared.Quantum
open Cryptography (Negligible)

variable {κ d : ℕ}

/-- An inverter on strings of length `κ`, given by the state that it outputs for each input and each oracle. -/
abbrev Inverter (κ : ℕ) : Type := BitString κ → LengthPreserving → Op (BitString κ)

/-- The output has polynomial degree in the values of the oracle. By the polynomial method, this holds of all inverters
that make polynomially many queries. -/
def HasPolynomialDegree (I : ∀ κ, Inverter κ) : Prop := ∃ d, PolyBounded d ∧ ∀ κ y, StateOfDegree (d κ) (I κ y)

namespace Inverter

/-- The probability of finding a preimage of `F x` for a uniform `x`. -/
def inversionProb (I : Inverter κ) (F : LengthPreserving) : ℝ :=
  (unif (BitString κ)).ex fun x => expectation (proj (F κ · = F κ x)) (I (F κ x) F)

/-- The probability of finding a preimage of a uniform string. -/
def preimageProb (I : Inverter κ) (F : LengthPreserving) : ℝ :=
  (unif (BitString κ)).ex fun y => expectation (proj (F κ · = y)) (I y F)

theorem inversionProb_eq (I : Inverter κ) {F : LengthPreserving} (h : IsPermutation F) :
    I.inversionProb F = I.preimageProb F :=
  ex_unif_comp (law_bijective (h κ)) fun y => expectation (proj (F κ · = y)) (I y F)

variable {I : Inverter κ} (h : ∀ y, StateOfDegree d (I y))
include h

/-- Checking the answer takes one more value of `F`. -/
theorem preimageProb_ofDegree : ProbOfDegree (d + 1) I.preimageProb :=
  .ex (unif (BitString κ)) fun y => (h y).prob (fun F x => F κ x = y) <| .matrix fun x x' =>
    .entry (table := values) ⟨κ, x⟩ fun v => proj (fun _ : BitString κ => v = y) x x'

theorem preimageProb_le_of_small_range (F : LengthPreserving) {r : ℕ} (index : BitString κ → BitString r)
    (value : BitString r → BitString κ) : I.preimageProb (update F κ (value ∘ index)) ≤ 2 ^ r / 2 ^ κ :=
  calc _ ≤ (unif (BitString κ)).pr fun y => ∃ i, y = value i := by
        rw [Law.pr_eq]
        refine Law.ex_mono _ fun y => ?_
        split_ifs with taken
        · exact (isEffect_proj _).expectation_le_one ((h y).isDensity _)
        · rw [expectation_proj, update_self]
          exact (Finset.sum_eq_zero fun x _ => ite_eq_right fun hit => taken ⟨index x, hit.symm⟩).le
    _ ≤ _ := (Law.pr_exists_le_card_mul_const _ fun i => (pr_unif_eq (value i)).le).trans_eq (by simp [div_eq_mul_inv])

theorem ex_preimageProb_le (F : LengthPreserving) :
    (uniformPermutation κ).ex (fun g => I.preimageProb (update F κ g)) ≤ (8 * (d + 1) ^ 3 + 1 : ℕ) / 2 ^ (κ / 2) := by
  have likeFunction := (abs_le.1 ((preimageProb_ofDegree h).switch_one_length F κ)).1
  have likeSmallRange := (preimageProb_ofDegree h).ex_le_of_small_range F (r := κ / 2)
    (preimageProb_le_of_small_range h F)
  have sparse : (2 : ℝ) ^ (κ / 2) / 2 ^ κ ≤ 1 / 2 ^ (κ / 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have longer : (4 * (d + 1 : ℕ) ^ 3 / 2 ^ κ : ℝ) ≤ 4 * (d + 1 : ℕ) ^ 3 / 2 ^ (κ / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  calc _ ≤ 2 * (4 * (d + 1 : ℕ) ^ 3 / 2 ^ (κ / 2) : ℝ) + 1 / 2 ^ (κ / 2) := by linarith
    _ = _ := by push_cast; ring

theorem abs_integral_preimageProb_le :
    |∫ F, I.preimageProb F ∂randomPermutation| ≤ (8 * (d + 1) ^ 3 + 1 : ℕ) / 2 ^ (κ / 2) := by
  rw [abs_of_nonneg (MeasureTheory.integral_nonneg (preimageProb_ofDegree h).nonneg)]
  exact integral_le_of_redrawLengths (preimageProb_ofDegree h).integrable κ (κ + 1) fun F =>
    (ex_redrawLengths_succ ..).trans_le (ex_preimageProb_le h F)

end Inverter

/-- Each inverter of polynomial degree has negligible success for almost every permutation. -/
theorem HasPolynomialDegree.ae_negligible {I : ∀ κ, Inverter κ} (h : HasPolynomialDegree I) :
    ∀ᵐ F ∂randomPermutation, Negligible fun κ => (I κ).inversionProb F := by
  obtain ⟨d, polynomial, degree⟩ := h
  have small : Negligible fun κ => 1 / 2 ^ (κ / 2) :=
    Negligible.inv_two_pow.comp (k := (· / 2)) (c := 2) <| (eventually_ge_atTop 6).mono fun κ large =>
      calc κ ≤ 3 * (κ / 2) := by omega
        _ ≤ (κ / 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have onAverage : Negligible fun κ => ∫ F, (I κ).preimageProb F ∂randomPermutation :=
    (small.poly_mul (m := fun κ => 8 * (d κ + 1) ^ 3 + 1) (by fun_prop)).of_le <| .of_forall fun κ =>
      (Inverter.abs_integral_preimageProb_le (degree κ)).trans_eq (div_eq_mul_one_div _ _)
  have inverting (κ) := Inverter.preimageProb_ofDegree (degree κ)
  filter_upwards [ae_isPermutation, ae_negligible_of_integral (fun κ => (inverting κ).integrable)
    (fun κ => (inverting κ).nonneg) onAverage] with F permutation oneWay
  simpa only [Inverter.inversionProb_eq _ permutation] using oneWay

end NoQuantumKEM
