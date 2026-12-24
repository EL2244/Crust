import Froberg.Background.Forms
/-!
# Powers of distinct variables leave exactly the prediction

The quotient has a basis of the monomials that none of the powers divides. Adding the power xᵈ to the list
removes the multiples of xᵈ, and so multiplies the generating series of these monomials by 1 - z^d.
-/
noncomputable section
namespace Froberg.Examples
open Finset MvPolynomial

variable {F α : Type*} [Field F] {n : ℕ} (v : α → Fin n) (d : α → ℕ)

open Classical in
/-- The monomials of degree `e` that are divisible by none of the powers `X (v i) ^ d i` with `i ∈ s`. -/
def standardMonomials (s : Finset α) (e : ℕ) : Finset (Fin n →₀ ℕ) :=
  {μ ∈ monomialsOfDegree (Fin n) e | ∀ i ∈ s, μ (v i) < d i}

theorem mem_standardMonomials {s : Finset α} {e : ℕ} {μ : Fin n →₀ ℕ} :
    μ ∈ standardMonomials v d s e ↔ ∑ j, μ j = e ∧ ∀ i ∈ s, μ (v i) < d i := by
  simp [standardMonomials]

/-- A polynomial lies in the ideal of the powers exactly when each of its monomials is divisible by one. -/
theorem mem_span_powers {p : Poly F n} :
    p ∈ Ideal.span (Set.range fun i => (X (v i) ^ d i : Poly F n)) ↔ ∀ μ ∈ support p, ∃ i, d i ≤ μ (v i) := by
  simp only [X_pow_eq_monomial]
  rw [Set.range_comp' (fun μ => monomial μ (1 : F)), mem_ideal_span_monomial_image]
  simp

/-- So the Hilbert series of the quotient counts the other monomials. -/
theorem hilbertSeries_powers [Fintype α] : hilbertSeries (Poly.forms F n) (fun i => X (v i) ^ d i) =
    PowerSeries.mk fun e => ((standardMonomials v d univ e).card : ℝ) := by
  refine congrArg PowerSeries.mk (funext fun e => congrArg Nat.cast ?_)
  set I := (Ideal.span (Set.range fun i => (X (v i) ^ d i : Poly F n))).restrictScalars F
  have divisible :
      Poly.forms F n e ⊓ I = restrictSupport F ↑(monomialsOfDegree (Fin n) e \ standardMonomials v d univ e) := by
    ext p
    simp only [I, Submodule.mem_inf, Submodule.restrictScalars_mem, mem_span_powers, Poly.forms,
      homogeneousSubmodule_eq, mem_restrictSupport, mem_coe, mem_sdiff, mem_standardMonomials, mem_monomialsOfDegree,
      mem_univ, true_imp_iff, ← forall_and, ← not_lt, ← not_forall]
    exact forall_congr' fun μ => imp_congr_right fun _ => by tauto
  have total := dimModulo_add_finrank_inf (Poly.forms F n e) I
  have split := card_sdiff_add_card_eq_card (s := standardMonomials v d univ e) (t := monomialsOfDegree (Fin n) e)
    fun μ hμ => mem_monomialsOfDegree.2 ((mem_standardMonomials v d).1 hμ).1
  rw [divisible, finrank_restrictSupport, Poly.finrank_forms, Nat.multichoose_eq] at total
  rw [card_monomialsOfDegree, Fintype.card_fin] at split
  omega

variable {v}

/-- The standard monomials that a new power divides are its products with the standard monomials. -/
theorem card_divisible (hv : Function.Injective v) {s : Finset α} {a : α} (ha : a ∉ s) (e : ℕ) :
    #{μ ∈ standardMonomials v d s e | d a ≤ μ (v a)} = if d a ≤ e then #(standardMonomials v d s (e - d a)) else 0 := by
  have shift (μ : Fin n →₀ ℕ) : μ + Finsupp.single (v a) (d a) ∈ standardMonomials v d s e ↔
      d a ≤ e ∧ μ ∈ standardMonomials v d s (e - d a) := by
    rw [mem_standardMonomials, mem_standardMonomials, ← and_assoc]
    refine and_congr ?_ (forall_congr' fun i => imp_congr_right fun hi => ?_)
    · simp [sum_add_distrib, Finsupp.single_apply]; omega
    · simp [Finsupp.single_apply, hv.ne (show a ≠ i from fun h => ha (h ▸ hi))]
  have divide {μ} (hμ : μ ∈ {μ ∈ standardMonomials v d s e | d a ≤ μ (v a)}) :
      ∃ ν, ν + Finsupp.single (v a) (d a) = μ ∧ d a ≤ e ∧ ν ∈ standardMonomials v d s (e - d a) := by
    have h := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (mem_filter.1 hμ).2)
    exact ⟨_, h, (shift _).1 (h.symm ▸ (mem_filter.1 hμ).1)⟩
  split_ifs with h
  · exact (card_bij (fun μ _ => μ + Finsupp.single (v a) (d a))
      (fun μ hμ => mem_filter.2 ⟨(shift μ).2 ⟨h, hμ⟩, by simp⟩) (fun _ _ _ _ => add_right_cancel)
      fun μ hμ => (divide hμ).imp fun _ hν => ⟨hν.2.2, hν.1⟩).symm
  · exact card_eq_zero.2 (eq_empty_of_forall_notMem fun μ hμ => (divide hμ).elim fun _ hν => h hν.2.1)

theorem series_standardMonomials (hv : Function.Injective v) (s : Finset α) :
    (PowerSeries.mk fun e => ((standardMonomials v d s e).card : ℝ)) =
      (∏ i ∈ s, (1 - z ^ d i)) * (1 - z)⁻¹ ^ n := by
  induction s using cons_induction with
  | empty =>
    ext e
    rw [prod_empty, one_mul, coeff_inv_one_sub_pow]
    simp [standardMonomials, Nat.multichoose_eq, card_monomialsOfDegree]
  | cons a s ha ih =>
    ext e
    have rest : standardMonomials v d (cons a s ha) e =
        standardMonomials v d s e \ {μ ∈ standardMonomials v d s e | d a ≤ μ (v a)} := by
      ext μ
      simp only [mem_sdiff, mem_filter, mem_standardMonomials, forall_mem_cons, ← not_lt]
      tauto
    have split := card_sdiff_add_card_eq_card (filter_subset (fun μ => d a ≤ μ (v a)) (standardMonomials v d s e))
    rw [← rest, card_divisible d hv ha] at split
    rw [prod_cons, mul_assoc, ← ih, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', eq_sub_iff_add_eq]
    simp only [PowerSeries.coeff_mk]
    exact_mod_cast split

end Froberg.Examples
