import DualDistance.Expander.Graph.Sites

/-!
# The number of sites

A site has `m` coefficients beyond its constant term, so there are at most `Q ^ (4 m)` sites. In the other direction, a
product of `j ≤ m` nontrivial moves, whose kinds alternate between `θ` and `1 - θ`, has degree exactly `j` in `τ`. So
these products are distinct, and there are at least `(Q - 1) ^ m` sites. The paper uses products of half the length,
with any sequence of kinds.
-/

noncomputable section
namespace DualDistance.Skew.Site
open Finset

variable {K : Type} {r m j : ℕ} [Field K] [Fintype K] [hK : QuarticField K r] {g : Site K m} {θ θ' t : K}

theorem card_block : Nat.card (Block K) = (r ^ 4) ^ 4 := by
  rw [show Nat.card (Block K) = Nat.card (Fin 2 → Fin 2 → K) from rfl]
  simp [hK.card_eq, ← pow_mul]

/-- There are at most `Q ^ (4 m)` sites. -/
theorem card_le : Fintype.card (Site K m) ≤ (r ^ 4) ^ (4 * m) := by
  have injective : Function.Injective fun (g : Site K m) (j : Fin m) => coeff (mat g) (j + 1) := fun g g' h => by
    obtain ⟨c, constant, hc⟩ := exists_coeffs g
    obtain ⟨c', constant', hc'⟩ := exists_coeffs g'
    refine mat_injective (hc.trans (.trans (ofCoeffs_congr ?_) hc'.symm))
    rintro (_ | j) hj
    · rw [constant, constant']
    · simpa only [hc, hc', coeff_ofCoeffs _ hj] using congrFun h ⟨j, hj⟩
  rw [← Nat.card_eq_fintype_card, pow_mul, ← card_block (K := K)]
  exact (Nat.card_le_card_of_injective _ injective).trans_eq (by rw [Nat.card_fun, Nat.card_fin])

/-- The first row of the coefficient of `τʲ`, times the column `(1, θ)`. If this is not zero, then a move of the kind
`θ` brings in the next power of `τ`. -/
def lead (g : Site K m) (j : ℕ) (θ : K) : K := coeff (mat g) j 0 0 + coeff (mat g) j 0 1 * θ

theorem lead_mul_move (hj : j < m) (top : coeff (mat g) (j + 1) = 0) (θ t θ' : K) :
    lead (g * move θ t) (j + 1) θ' = t * twist K 1 (lead g j θ) * (θ + θ') := by
  rw [lead, coeff_mul_move g θ t hj, top, lead]
  simp [Matrix.mul_apply, Fin.sum_univ_two, rankOne, twist_apply K 1 θ]
  ring

/-- The site `g` has degree `j`, and a nontrivial move of the kind `θ` would raise it. -/
structure HasDegree (g : Site K m) (j : ℕ) (θ : K) : Prop where
  coeff_eq_zero : ∀ k, j ≤ k → k < m → coeff (mat g) (k + 1) = 0
  lead_ne_zero : lead g j θ ≠ 0

/-- A nontrivial move raises the degree, and then a move of the other kind would raise it again. -/
theorem HasDegree.mul_move (h : HasDegree g j θ) (hj : j < m) (ht : t ≠ 0) :
    HasDegree (g * move θ t) (j + 1) (1 - θ) where
  coeff_eq_zero := by
    rintro (_ | k) low high
    · omega
    · rw [coeff_mul_move g θ t high, h.coeff_eq_zero _ (by omega) high, h.coeff_eq_zero k (by omega) (by omega)]
      simp
  lead_ne_zero := by
    rw [lead_mul_move hj (h.coeff_eq_zero j le_rfl hj), add_sub_cancel, mul_one]
    exact mul_ne_zero ht (pow_ne_zero _ h.lead_ne_zero)

theorem hasDegree_one : HasDegree (1 : Site K m) 0 0 where
  coeff_eq_zero k _ hk := by
    rw [map_one, ← term_zero_one (K := K), term_eq, coeff_ofCoeffs _ hk]
    simp
  lead_ne_zero := by rw [lead, coeff_zero]; simp

/-- A move that raises the degree can be read off from its result. -/
theorem HasDegree.eq_of_mul_move_eq {g' : Site K m} {t' : K} (h : HasDegree g j θ) (h' : HasDegree g' j θ) (hj : j < m)
    (same : g * move θ t = g' * move θ t') : t = t' := by
  by_contra ne
  have raised := (h.mul_move hj (sub_ne_zero.2 ne)).lead_ne_zero
  rw [sub_eq_add_neg t, move_add, ← mul_assoc, same, mul_assoc, ← move_add, add_neg_cancel, move_zero, mul_one, lead,
    h'.coeff_eq_zero j le_rfl hj] at raised
  simp at raised

/-- There are at least `(Q - 1) ^ m` sites. -/
theorem le_card : (r ^ 4 - 1) ^ m ≤ Fintype.card (Site K m) := by
  classical
  suffices ∀ j ≤ m, ∃ (θ : K) (s : Finset (Site K m)), #s = (r ^ 4 - 1) ^ j ∧ ∀ g ∈ s, HasDegree g j θ by
    obtain ⟨_, s, hs, -⟩ := this m le_rfl
    exact hs ▸ card_le_univ s
  intro j hj
  induction j with
  | zero => exact ⟨0, {1}, rfl, by simpa using hasDegree_one⟩
  | succ j ih =>
    obtain ⟨θ, s, hs, degree⟩ := ih (by omega)
    refine ⟨1 - θ, (s ×ˢ univ.erase 0).image fun p => p.1 * move θ p.2, ?_, ?_⟩
    · rw [card_image_of_injOn, card_product, hs, card_erase_of_mem (mem_univ _), card_univ, hK.card_eq, pow_succ _ j]
      rintro ⟨g, t⟩ hp ⟨g', t'⟩ hp' same
      obtain rfl : t = t' := (degree g (mem_product.1 hp).1).eq_of_mul_move_eq (degree g' (mem_product.1 hp').1) hj same
      exact Prod.ext (mul_right_cancel same) rfl
    · refine forall_mem_image.2 fun p hp => ?_
      exact (degree _ (mem_product.1 hp).1).mul_move hj (ne_of_mem_erase (mem_product.1 hp).2)

end DualDistance.Skew.Site
