import PermutedCodes.Interpolation.Hasse
import PermutedCodes.Statements

/-!
# Vanishing along a flat (Lemma 9.2)

Under heavy noise we guess only *which* entries of a column `a` are wrong, a set `E`. The points that agree with `a`
outside `E` form a flat. A polynomial vanishes to order `m` on the whole flat if its expansion at `a` has no monomial of
degree below `m` in the variables outside `E`. If the degree is a large multiple of `m`, those monomials are a tiny
fraction of all.
-/

noncomputable section

namespace PermutedCodes.HeavyNoise

open Finset MvPolynomial

variable {K : Type} [Field K] {T τ m k : ℕ} {E : Finset (Fin T)}

/-- The monomials of degree at most `τ` that have degree below `m` in the variables outside `E`. -/
def flatExponents (τ m : ℕ) (E : Finset (Fin T)) : Finset (Fin T → ℕ) := {β ∈ exponents T τ | ∑ t ∈ Eᶜ, β t < m}

/-- **Lemma 9.2(b).** If these monomials are absent at `a`, the polynomial vanishes to order `m` on the flat through `a`. -/
theorem vanishes_on_flat {Ψ : MvPolynomial (Fin T) K} {a a' : Fin T → K} (hΨ : Ψ ∈ polys K T τ)
    (absent : ∀ β ∈ flatExponents τ m E, hasse β a Ψ = 0) (agree : ∀ t ∉ E, a' t = a t) : Ψ.VanishesToOrder a' m := by
  refine vanishesToOrder_iff.2 fun β hβ => ?_
  rw [← sub_add_cancel a' a, ← hasse_taylor, hasse_eq_sum]
  refine sum_eq_zero fun s hs => ?_
  -- A monomial `s` that is present at `a` exceeds `β` in some variable outside `E`, and there `a' - a` is zero.
  have present : hasse s a Ψ ≠ 0 := by simpa [hasse_apply] using hs
  have low : ∑ t, s t ≤ τ := not_lt.1 fun h => present (hasse_eq_zero_of_lt hΨ h)
  have high : m ≤ ∑ t ∈ Eᶜ, s t := not_lt.1 fun h => present (absent s (mem_filter.2 ⟨mem_exponents.2 low, h⟩))
  obtain ⟨t, ht, lt⟩ := exists_lt_of_sum_lt (((sum_le_sum_of_subset (subset_univ Eᶜ)).trans_lt hβ).trans_le high)
  rw [prod_eq_zero (mem_univ t), mul_zero]
  simp [agree t (mem_compl.1 ht), Nat.sub_ne_zero_of_lt lt]

/-- Such a monomial is a monomial of degree at most `m` times a monomial in the variables of `E`. -/
theorem card_flatExponents_le : #(flatExponents τ m E) ≤ 2 ^ (T + m) * (#E + τ).choose #E := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ T))
  rw [← card_exponents, ← card_exponents, ← card_product]
  refine card_le_card_of_injOn (fun β => (fun t => if t ∈ Eᶜ then β t else 0, fun i => β (E.equivFin.symm i)))
    (fun β hβ => ?_) fun β _ γ _ h => _root_.funext fun t => ?_
  · obtain ⟨low, outside⟩ := mem_filter.1 hβ
    refine mem_product.2 ⟨mem_exponents.2 ?_, mem_exponents.2 ?_⟩
    · simpa only [sum_ite_mem, univ_inter] using outside.le
    · rw [E.equivFin.symm.sum_comp fun t => β t, sum_coe_sort]
      exact (sum_le_sum_of_subset (subset_univ E)).trans (mem_exponents.1 low)
  · by_cases ht : t ∈ E
    · simpa using congrFun (congrArg Prod.snd h) (E.equivFin ⟨t, ht⟩)
    · simpa [ht] using congrFun (congrArg Prod.fst h) t

/-- As long as the degree is `ρ` times the number of variables, each new variable multiplies the dimension by `ρ`. -/
theorem pow_mul_choose_le {ρ R : ℕ} (d : ℕ) (h : ρ * (R + d) ≤ τ) :
    ρ ^ d * (R + τ).choose R ≤ (R + d + τ).choose (R + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ih := ih ((Nat.mul_le_mul_left _ (by omega)).trans h)
    refine Nat.le_of_mul_le_mul_right (c := R + (d + 1)) ?_ (by omega)
    calc ρ ^ (d + 1) * (R + τ).choose R * (R + (d + 1))
        = ρ * (R + (d + 1)) * (ρ ^ d * (R + τ).choose R) := by ring
      _ ≤ (R + d + τ + 1) * (R + d + τ).choose (R + d) := Nat.mul_le_mul (by omega) ih
      _ = _ := by rw [Nat.add_one_mul_choose_eq, Nat.add_right_comm _ τ 1]; rfl

/-- The number `R = ⌊(1 - 1 / 2k) T⌋` of errors that the test allows in a column of height `T`. -/
def maxErrors (k T : ℕ) : ℕ := (2 * k - 1) * T / (2 * k)

theorem maxErrors_le (k T : ℕ) : maxErrors k T ≤ T :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le ..))

theorem le_maxErrors_iff (hk : 0 < k) {n : ℕ} : n ≤ maxErrors k T ↔ n * (2 * k) + T ≤ 2 * k * T := by
  have : T ≤ 2 * k * T := Nat.le_mul_of_pos_left _ (by omega)
  rw [maxErrors, Nat.le_div_iff_mul_le (by omega), Nat.sub_mul]
  omega

theorem rho_pos (hk : 0 < k) : 0 < rho k := Nat.pow_pos (by omega)

/-- **Lemma 9.2(a).** One flat takes at most a fraction `(4 k) ^ -T` of the dimension. -/
theorem card_flatExponents_mul_le (hk : 0 < k) (hE : #E = maxErrors k T) :
    #(flatExponents (rho k * T) T E) * (4 * k) ^ T ≤ (T + rho k * T).choose T := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hE ▸ maxErrors_le k T)
  have spare : T ≤ 2 * k * d := by
    have := (le_maxErrors_iff hk).1 hE.le
    have : 2 * k * T = #E * (2 * k) + 2 * k * d := by rw [mul_comm #E, ← mul_add, ← hd]
    omega
  calc #(flatExponents (rho k * T) T E) * (4 * k) ^ T
      ≤ 2 ^ (T + T) * (#E + rho k * T).choose #E * (4 * k) ^ T := Nat.mul_le_mul_right _ card_flatExponents_le
    _ = (16 * k) ^ T * (#E + rho k * T).choose #E := by
      rw [show 16 * k = 2 * 2 * (4 * k) by ring, mul_pow (2 * 2), mul_pow 2]; ring
    _ ≤ rho k ^ d * (#E + rho k * T).choose #E :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) spare).trans_eq (pow_mul ..))
    _ ≤ _ := by simpa only [← hd] using pow_mul_choose_le (ρ := rho k) (R := #E) d le_rfl

end PermutedCodes.HeavyNoise
