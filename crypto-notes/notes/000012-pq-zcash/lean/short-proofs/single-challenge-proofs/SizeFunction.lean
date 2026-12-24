import Mathlib
open Finset Polynomial
namespace RingViewUnique
variable {O F : Type*} [CommRing O] [Field F]

/-- Size function on O: triangle inequality, nonzero multiples of q have size ≥ Q. -/
structure Sz (q : O) (nrm : O → ℝ) (Q : ℝ) : Prop where
  sub : ∀ x y, nrm (x - y) ≤ nrm x + nrm y
  big : ∀ x, q ∣ x → nrm x < Q → x = 0

/-- Uniqueness of V = v/e: 8 T B < Q makes two pairs (e, v), (e', v') give the same ratio. -/
theorem cross {q : O} {nrm Q} (S : Sz q nrm Q) {T B : ℝ} (hT : 0 ≤ T) (hQ : 8 * T * B < Q) (ψ e v e' v' : O)
    (h : q ∣ e * ψ - v) (h' : q ∣ e' * ψ - v') (he : ∀ x, nrm (e * x) ≤ 2 * T * nrm x)
    (he' : ∀ x, nrm (e' * x) ≤ 2 * T * nrm x) (hv : nrm v ≤ 2 * B) (hv' : nrm v' ≤ 2 * B) :
    e' * v = e * v' := by
  rw [← sub_eq_zero]
  apply S.big
  · have := (h'.mul_left e).sub (h.mul_left e')
    convert this using 1; ring
  · have := S.sub (e' * v) (e * v')
    nlinarith [he v', he' v]


/-- One class: passing typical coins share 2av - Σ n_i c_i over O. -/
theorem one_class {ι : Type*} [Fintype ι] {q : O} {nrm Q} (S : Sz q nrm Q) (φ0 a : O) (φ n c c' : ι → O) (v v' : O)
    (hn : ∀ i, q ∣ a * (2 * φ i) - n i) (hv : q ∣ v - (φ0 + ∑ i, c i * φ i))
    (hv' : q ∣ v' - (φ0 + ∑ i, c' i * φ i)) (t : nrm (2 * a * v - ∑ i, n i * c i) < Q / 2)
    (t' : nrm (2 * a * v' - ∑ i, n i * c' i) < Q / 2) :
    2 * a * v - ∑ i, n i * c i = 2 * a * v' - ∑ i, n i * c' i := by
  have k : ∀ (c : ι → O) v, q ∣ v - (φ0 + ∑ i, c i * φ i) → q ∣ 2 * a * v - ∑ i, n i * c i - 2 * a * φ0 := by
    intro c v h
    convert (h.mul_left (2 * a)).add (dvd_sum (s := univ) fun i _ => (hn i).mul_left (c i)) using 1
    have : ∑ i, c i * (a * (2 * φ i) - n i) = 2 * a * ∑ i, c i * φ i - ∑ i, n i * c i := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  rw [← sub_eq_zero]
  apply S.big
  · convert (k c v hv).sub (k c' v' hv') using 1; ring
  · linarith [S.sub (2 * a * v - ∑ i, n i * c i) (2 * a * v' - ∑ i, n i * c' i)]

/-- **k' ≥ k breaks the last case.** Columns z_i/2 (z_i lifts of the coefficients of Z), mask -1/2:
EVERY coin has an integral response v = (Σ z_i c_i - 1)/2, and its parity moves with the lift of c_i
at fixed x, so no view exists. -/
theorem needs_lt [IsDomain O] (red : O →+* F) (ker : ∀ x, red x = 0 ↔ 2 ∣ x) (two : (2:O) ≠ 0)
    (Z : F[X]) (k' : ℕ) (hk : Z.natDegree ≤ k') (z : Fin (k'+1) → O) (hz : ∀ i, red (z i) = Z.coeff i)
    (x : F) (hx : Z.eval x ≠ 0) (c : Fin (k'+1) → O) (hc : ∀ i, red (c i) = x ^ i.val / Z.eval x) :
    (∃ v, 2 * v = ∑ i, z i * c i - 1) ∧
    ∃ c' : Fin (k'+1) → O, (∀ i, red (c' i) = red (c i)) ∧
      ∀ v v', 2 * v = ∑ i, z i * c i - 1 → 2 * v' = ∑ i, z i * c' i - 1 → red v ≠ red v' := by
  have r2 : red 2 = 0 := (ker 2).2 dvd_rfl
  constructor
  · obtain ⟨v, hv⟩ := (ker (∑ i, z i * c i - 1)).1 (by
      simp only [map_sub, map_sum, map_mul, hz, hc, map_one, ← mul_div_assoc, ← sum_div]
      rw [Fin.sum_univ_eq_sum_range (fun i => Z.coeff i * x ^ i), ← eval_eq_sum_range' (by omega), div_self hx, sub_self])
    exact ⟨v, hv.symm⟩
  · let j : Fin (k'+1) := ⟨Z.natDegree, by omega⟩
    refine ⟨fun i => c i + if i = j then 2 else 0, fun i => by by_cases h : i = j <;> simp [h, r2], fun v v' h h' e => ?_⟩
    have : v' = v + z j := by
      apply mul_left_cancel₀ two
      simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true] at h' ⊢
      linear_combination h' - h
    rw [this, map_add, left_eq_add, hz] at e
    exact hx (by simp [leadingCoeff_eq_zero.1 e])
end RingViewUnique
#print axioms RingViewUnique.cross
#print axioms RingViewUnique.one_class
#print axioms RingViewUnique.needs_lt
