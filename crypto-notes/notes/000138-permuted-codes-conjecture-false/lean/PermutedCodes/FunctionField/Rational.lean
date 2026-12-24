import PermutedCodes.FunctionField.Genus

/-!
# The rational function field

The field `K(x)` has degree 1 over itself, so `x` has exactly one pole. The powers of `x` fill up the Riemann–Roch
spaces of the multiples of that pole, so the genus is 0.
-/

noncomputable section

namespace PermutedCodes

open Finset Module
open RatFunc (X)

variable {K : Type} [Field K] {P : Place K (RatFunc K)}

/-- The generator has just one pole, which is simple and rational. -/
private theorem exists_only_pole : ∃ P : Place K (RatFunc K), P.degree = 1 ∧ poles K X = Finsupp.single P 1 := by
  obtain ⟨P, pole⟩ := exists_pole (RatFunc.transcendental_X (K := K))
  have le := mul_degree_le_deg (poles_nonneg X) P
  have total : deg (poles K (X : RatFunc K)) = 1 := by
    simp [deg_poles_eq_finrank RatFunc.transcendental_X, RatFunc.finrank_eq_max_natDegree]
  have pos : 0 < poles K X P * P.degree := Int.mul_pos (by simpa using pole) (Int.natCast_pos.2 P.degree_pos)
  have simple : poles K X P = 1 := Int.eq_one_of_mul_eq_one_right (b := P.degree) (by simp) (by omega)
  exact ⟨P, by rw [simple] at le pos; omega, simple ▸ poles_eq_single (by omega)⟩

/-- `L(n P)` consists of the polynomials of degree at most `n`. -/
private theorem riemannRoch_eq_polynomials (rational : P.degree = 1) (pole : poles K X = Finsupp.single P 1) (n : ℕ) :
    finrank K (riemannRoch (Finsupp.single P n)) = n + 1 ∧
      riemannRoch (Finsupp.single P n) ≤ Submodule.span K (Set.range fun k : ℕ => X ^ k) := by
  have powers := linearIndependent_powers (RatFunc.transcendental_X (K := K))
  let V := Submodule.span K (Set.range fun k : Fin (n + 1) => (X : RatFunc K) ^ k.1)
  have dim : finrank K V = n + 1 := (finrank_span_eq_card (powers.comp _ Fin.val_injective)).trans (by simp)
  have le : V ≤ riemannRoch (Finsupp.single P n) := Submodule.span_le.2 <| Set.range_subset_iff.2 fun k => by
    simpa [pole] using pow_mem_riemannRoch_poles (K := K) (X : RatFunc K) k.is_le
  have upper := finrank_riemannRoch_single_le rational (m := -1) (n := n) (by omega)
  rw [Submodule.finrank_eq_zero.2 (riemannRoch_single_neg rational)] at upper
  rw [← Submodule.eq_of_le_of_finrank_le le (by omega)]
  exact ⟨dim, Submodule.span_mono (Set.range_subset_iff.2 fun k => ⟨k, rfl⟩)⟩

variable (K) in
/-- The field `K(x)` has genus 0. The only pole of `x` is simple and rational, and the functions with no other pole are the
polynomials. -/
theorem rational_function_field : ∃ infinity : Place K (RatFunc K),
    infinity.degree = 1 ∧ poles K X = Finsupp.single infinity 1 ∧ GenusAtMost K (RatFunc K) 0 ∧
    (∀ a : K, ∃ P : Place K (RatFunc K), P.HasValue X a) ∧
    ∀ f, (∀ P ≠ infinity, f ∈ P.atLeast 0) → f ∈ Submodule.span K (Set.range fun k : ℕ => X ^ k) := by
  obtain ⟨P, rational, pole⟩ := exists_only_pole (K := K)
  have polynomials := riemannRoch_eq_polynomials rational pole
  refine ⟨P, rational, pole, ?_, fun a => ?_, fun f hf => ?_⟩
  · refine genusAtMost_of_multiples (Finsupp.single P 1) (by simp [rational]) fun n => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, (polynomials n).1]
    simp [rational]
  · -- `x - a` has a pole, so it has a zero.
    have simple : P.ord X < 0 := by
      have : max 0 (-P.ord X) = 1 := (congrArg (· P) pole).trans Finsupp.single_eq_same
      omega
    have same :=
      (Place.ord_add_of_mem (P.ne_zero_of_ord_ne_zero simple.ne) (neg_mem (Place.mem_of_le (P.const_mem a) simple))).2
    rw [← sub_eq_add_neg] at same
    obtain ⟨Q, zero⟩ := exists_pole (P.transcendental (f := (X - algebraMap K _ a)⁻¹) (by rw [Place.ord_inv]; omega))
    exact ⟨Q, Q.mem_of_le_ord (by rw [Place.ord_inv] at zero; omega)⟩
  · refine (polynomials (P.ord f).natAbs).2 (mem_riemannRoch.2 fun Q => ?_)
    obtain rfl | ne := eq_or_ne P Q
    · exact P.mem_of_le_ord (by rw [Finsupp.single_eq_same]; omega)
    · simpa [ne] using hf Q ne.symm

end PermutedCodes
