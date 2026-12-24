import LpnToLwe.Circuits.Testing
import Shared.Algebra.Polynomial.Roots
import Shared.Probability.Basic

/-!
# Interpolation by gates

A circuit that knows each value of a polynomial with few terms and few roots can come to know the whole polynomial. It
tests each candidate at `h` points, chosen so that a wrong candidate agrees with the truth at few of them.
-/

noncomputable section
namespace LpnToLwe
open Finset Polynomial

variable {h j Δ : ℕ}

/-- Random points fall at most `j` times into each of the small sets `Z p`, if a union bound allows it. -/
theorem exists_points {P X : Type} [Fintype P] [Fintype X] [Nonempty X] [DecidableEq X] (Z : P → Finset X)
    (small : ∀ p, #(Z p) ≤ Δ) (count : Fintype.card P * (h * Δ) ^ (j + 1) < Fintype.card X ^ (j + 1)) :
    ∃ x : Fin h → X, ∀ p, #{i | x i ∈ Z p} ≤ j := by
  let bad (a : P × {s : Finset (Fin h) // #s = j + 1}) (x : Fin h → X) := ∀ i ∈ a.2.1, x i ∈ Z a.1
  have rare (a) : ((unif X).iid (Fin h)).pr (bad a) ≤ (Δ / Fintype.card X) ^ (j + 1) := by
    rw [Law.pr_pi_forall_mem (fun _ => unif X) a.2.1 fun _ x => x ∈ Z a.1, prod_const, a.2.2, pr_unif_mem]
    gcongr
    exact small _
  obtain ⟨x, good⟩ := ((unif X).iid (Fin h)).exists_forall_not (E := bad) <| calc
    _ ≤ (Fintype.card P * h.choose (j + 1) : ℕ) * (Δ / Fintype.card X : ℝ) ^ (j + 1) :=
      (sum_le_sum fun a _ => rare a).trans_eq (by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul])
    _ ≤ (Fintype.card P * h ^ (j + 1) : ℕ) * (Δ / Fintype.card X : ℝ) ^ (j + 1) := by
      gcongr
      exact Nat.choose_le_pow _ _
    _ < 1 := by
      rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos (Nat.cast_pos.2 Fintype.card_pos) _)]
      rw [mul_pow, ← mul_assoc] at count
      exact_mod_cast count
  refine ⟨x, fun p => not_lt.1 fun many => ?_⟩
  obtain ⟨s, sub, card⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  exact good (p, ⟨s, card⟩) fun i hi => (mem_filter.1 (sub hi)).2

variable {K ι T : Type} [Field K] [Fintype K] [Fintype ι] [Fintype T]

/-- The polynomial with the exponents `E` and the coefficients `c`, as a function. -/
def sparsePoly (E : ι → ℕ) (c : ι → K) (x : K) : K := ∑ k, c k * x ^ E k

theorem card_roots_sparsePoly [DecidableEq K] {E : ι → ℕ} {c : ι → K} (degree : ∀ k, E k ≤ Δ)
    (ne : sparsePoly E c ≠ 0) : #{x | sparsePoly E c x = 0} ≤ Δ := by
  have eval_eq (x) : sparsePoly E c x = (∑ k, C (c k) * X ^ E k).eval x := by simp [sparsePoly, eval_finsetSum]
  simp only [eval_eq]
  exact (card_filter_eval_eq_zero_le (fun zero => ne (funext fun x => by rw [eval_eq, zero]; simp)) _).trans
    (natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans (degree k))

/-- **Lemma 12.3.** Let `G y` be a tuple of polynomials, the `m`-th of which has the exponents `E m`. If its value at
each point is known, then a balanced set of gates, one for each such tuple, makes `G` known. -/
theorem interpolate {R Y : Type} [CommRing R] [Finite Y] {V : Submodule R (Y → R)} (E : T → ι → ℕ)
    (degree : ∀ m k, E m k ≤ Δ)
    (count : Fintype.card T * Fintype.card K ^ Fintype.card ι * (h * Δ) ^ (j + 1) < Fintype.card K ^ (j + 1))
    (G : Y → K → T → K) (sparse : ∀ y m, ∃ c, ∀ x, sparsePoly (E m) c x = G y x m) (known : ∀ x, Known V (G · x)) :
    (balancedGates h j).Builds V (Fintype.card K ^ (Fintype.card ι * Fintype.card T)) (Known · G) := by
  classical
  obtain ⟨point, few⟩ := exists_points (Δ := Δ) (h := h) (j := j)
    (fun p : T × (ι → K) => if sparsePoly (E p.1) p.2 = 0 then ∅ else univ.filter (sparsePoly (E p.1) p.2 · = 0))
    (fun p => by split_ifs with zero; exacts [Δ.zero_le, card_roots_sparsePoly (degree _) zero]) (by simpa using count)
  let tuple : (T → ι → K) →+ K → T → K := .mk' (fun c x m => sparsePoly (E m) (c m) x) fun _ _ => by
    ext; simp [sparsePoly, add_mul, sum_add_distrib]
  choose c hc using sparse
  let _ : Fintype tuple.range := .ofFinite _
  refine ((known_of_tests (fun i => (Pi.evalAddMonoidHom _ (point i)).comp tuple.range.subtype) ?_
    (fun y => ⟨G y, c y, funext fun x => funext fun m => hc y m x⟩) fun i => known (point i)).le ?_).imp
    fun _ _ known => known.comp Subtype.val
  · rintro ⟨_, c, rfl⟩ ne
    obtain ⟨m, hm⟩ : ∃ m, sparsePoly (E m) (c m) ≠ 0 :=
      not_forall.1 fun zero => ne (Subtype.ext (funext fun x => funext fun m => congrFun (zero m) x))
    refine (card_le_card fun i hi => ?_).trans (few (m, c m))
    have : sparsePoly (E m) (c m) (point i) = 0 := congrFun (mem_filter.1 hi).2 m
    simpa [hm]
  · exact (Fintype.card_le_of_surjective _ tuple.rangeRestrict_surjective).trans (by simp [pow_mul])

end LpnToLwe
