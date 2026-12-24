import Mathlib

/-!
# Matrices all of whose powers are irreducible

If the integer matrix `U` is irreducible modulo `3`, then no positive power of `1 + 3U` preserves a proper non-zero
rational subspace. Indeed, a further power has the form `1 + cV` with `c ≠ 0` and `V ≡ U` modulo `3`, and its invariant
subspaces are those of `V`.
-/

noncomputable section

namespace MappingClasses.Sanity

open Matrix

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem exists_pow_eq (x : R) (pos : 0 < n) :
    ∃ (k j : ℕ) (e : R), ((1 + 3 * x) ^ n) ^ k = 1 + 3 ^ (j + 1) * (x + 3 * e) := by
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases dvd : 3 ∣ n
  · obtain ⟨m, rfl⟩ := dvd
    obtain ⟨k, j, e, eq⟩ := ih m (by omega) (by omega)
    refine ⟨k, j + 1, e + 3 ^ j * (x + 3 * e) ^ 2 + 3 ^ j * 3 ^ j * (x + 3 * e) ^ 3, ?_⟩
    rw [pow_mul', pow_right_comm _ 3, eq]
    ring
  have square : n * n % 3 = 1 := by
    obtain h | h : n % 3 = 1 ∨ n % 3 = 2 := by omega
    all_goals rw [Nat.mul_mod, h]
  obtain ⟨q, hq⟩ : ∃ q, n * n = 3 * q + 1 := ⟨n * n / 3, by omega⟩
  obtain ⟨e, eq⟩ := sq_dvd_add_pow_sub_sub (3 * x) 1 (3 * q + 1)
  exact ⟨n, 0, q * x + x ^ 2 * e, by rw [← pow_mul, hq]; push_cast at eq; linear_combination eq⟩

/-- An additive map that vanishes on the powers of `(1 + 3x)ⁿ` vanishes modulo `3` on the powers of `x`. -/
private theorem three_dvd (x : R) (pos : 0 < n) (L : R →+ ℤ) (zero : ∀ k, L (((1 + 3 * x) ^ n) ^ k) = 0) (i : ℕ) :
    3 ∣ L (x ^ i) := by
  obtain ⟨k, j, e, eq⟩ := exists_pow_eq x pos
  have scale (c : ℕ) (y : R) : L (c * y) = c * L y := by simpa using map_nsmul L c y
  have all (m : ℕ) : L (((1 + 3 * x) ^ n) ^ m * (x + 3 * e) ^ i) = 0 := by
    induction i generalizing m with
    | zero => simpa using zero m
    | succ i ih =>
      refine (mul_eq_zero.1 ((scale (3 ^ (j + 1)) _).symm.trans ?_)).resolve_left (by positivity)
      rw [← sub_self 0, ← congrArg₂ (· - ·) (ih (m + k)) (ih m), ← map_sub, pow_add _ m, eq]
      generalize ((1 + 3 * x) ^ n) ^ m = y
      generalize x + 3 * e = z
      exact congrArg L (by push_cast; ring)
  obtain ⟨y, hy⟩ : 3 ∣ x ^ i - (x + 3 * e) ^ i := .trans ⟨-e, by ring⟩ (sub_dvd_pow_sub_pow ..)
  exact ⟨L y, by simpa [← hy, by simpa using all 0] using scale 3 y⟩

/-- The orbit of a non-zero vector under a power of `1 + 3U` lies in no hyperplane, if the same holds for `U` modulo
`3`. -/
theorem eq_zero_of_forall_pow {U : Matrix ι ι ℤ}
    (irreducible : ∀ u v : ι → ℤ, (∀ k, 3 ∣ u ⬝ᵥ (U ^ k *ᵥ v)) → (∀ i, 3 ∣ u i) ∨ ∀ i, 3 ∣ v i) (pos : 0 < n)
    {u v : ι → ℤ} (zero : ∀ k, u ⬝ᵥ (((1 + 3 * U) ^ n) ^ k *ᵥ v) = 0) : u = 0 ∨ v = 0 := by
  have third {u : ι → ℤ} (ne : u ≠ 0) (dvd : ∀ i, 3 ∣ u i) :
      ∃ w : ι → ℤ, w ≠ 0 ∧ ∑ i, (w i).natAbs < ∑ i, (u i).natAbs ∧ u = (3 : ℤ) • w := by
    choose w hw using dvd
    obtain ⟨i, hi : u i ≠ 0⟩ := Function.ne_iff.1 ne
    exact ⟨w, by rintro rfl; simp [hw] at hi, Finset.sum_lt_sum (fun j _ => by have := hw j; omega)
      ⟨i, Finset.mem_univ i, by have := hw i; omega⟩, funext hw⟩
  induction size : ∑ i, (u i).natAbs + ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing u v with | _ N ih
  by_contra! ne
  obtain ⟨L, hL⟩ : ∃ L : Polynomial ℤ →+ ℤ, ∀ p, L p = u ⬝ᵥ (Polynomial.aeval U p *ᵥ v) :=
    ⟨.mk' (fun p => u ⬝ᵥ (Polynomial.aeval U p *ᵥ v)) (by simp [add_mulVec]), fun _ => rfl⟩
  obtain dvd | dvd := irreducible u v <| by
    simpa [hL] using three_dvd Polynomial.X pos L (by simpa [hL, map_ofNat] using zero)
  · obtain ⟨w, hw, lt, rfl⟩ := third ne.1 dvd
    exact (ih _ (by omega) (u := w) (v := v)
      (fun k => by have := zero k; rw [smul_dotProduct] at this; simpa) rfl).elim hw ne.2
  · obtain ⟨w, hw, lt, rfl⟩ := third ne.2 dvd
    exact (ih _ (by omega) (u := u) (v := w)
      (fun k => by have := zero k; rw [mulVec_smul, dotProduct_smul] at this; simpa) rfl).elim ne.1 hw

end MappingClasses.Sanity
