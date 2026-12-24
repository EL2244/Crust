import ModThree.Background.Cube
import Shared.Algebra.MvPolynomial.Symmetrization
import Shared.Algebra.Primes.Lucas
import Shared.LinearAlgebra.Binomial

/-!
# What a polynomial can count (Lemma 3.2)

If `L` is a weighted count of the bits, then `C(L, k)` has degree at most `k`. By Lucas's theorem, the digits of `L` are
such binomial coefficients. We use Vandermonde's identity where the paper reads off a coefficient of `(1 + z)ᴸ`.
-/

noncomputable section

namespace ModThree

open Finset

variable {ι R : Type} [CommRing R] {E : ℕ}

/-- The binary digit of `L` that is worth `E`, namely `⌊L / E⌋ mod 2`. -/
def digit (E : ℕ) (L : ℤ) : ZMod 2 := (L / E : ℤ)

theorem digit_add_mul (pos : 0 < E) (L t : ℤ) : digit E (L + t * E) = digit E L + t := by
  rw [digit, Int.add_mul_ediv_right _ _ (by omega), Int.cast_add, digit]

theorem digit_add_self (pos : 0 < E) (L : ℤ) : digit E (L + E) = digit E L + 1 := by
  simpa using digit_add_mul pos L 1

theorem digit_congr (pos : 0 < E) {L L' : ℤ} (h : (L : ZMod (2 * E)) = L') : digit E L = digit E L' := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  rw [show L' = L + 2 * t * E by push_cast at ht; linarith, digit_add_mul pos, Int.cast_mul,
    show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul, add_zero]

/-- Lucas's theorem: modulo 2, `C(L, 2ᵃ)` is the digit of `L` that is worth `2ᵃ`. -/
theorem choose_eq_digit (a L : ℕ) : (L.choose (2 ^ a) : ZMod 2) = digit (2 ^ a) L := by
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (Choose.choose_pow_modEq_div a), digit, ← Int.natCast_div, Int.cast_natCast]

/-- For a weighted count `L`, the function `C(L, k)` has degree at most `k`. -/
theorem degree_choose (c₀ : ℕ) (c : ι → ℕ) (s : Finset ι) (k : ℕ) :
    HasCubeDegreeLE (fun x => ((c₀ + ∑ i ∈ s, c i * bit (x i)).choose k : R)) k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => exact HasDegreeLEIn.const (c₀.choose k : R)
  | insert i s hi ih =>
    have term (j : ℕ) : HasCubeDegreeLE (fun x => ((c i * bit (x i)).choose j : R)) j := by
      cases j with
      | zero => simpa using HasDegreeLEIn.const 1
      | succ j => exact (hasCubeDegreeLE_comp_apply (fun b => ((c i * bit b).choose (j + 1) : R)) i).mono (by omega)
    refine (HasDegreeLEIn.sum (I := range (k + 1)) fun j hj => ((term j).mul (ih (k - j))).mono (by grind)).congr fun x => ?_
    rw [sum_insert hi, add_left_comm, Nat.add_choose_eq_sum_range (c i * _)]
    simp

variable [Fintype ι]

/-- Modulo `p`, every function of the weight modulo `pᵃ` has degree less than `pᵃ`. -/
theorem CountsModulo.degree {p a : ℕ} [prime : Fact p.Prime] {P : (ι → Bool) → ZMod p} (hP : CountsModulo (p ^ a) P) :
    HasCubeDegreeLE P (p ^ a - 1) := by
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff P).1 hP
  have pos : 0 < p ^ a := Nat.pow_pos prime.out.pos
  -- The test whether `w ≡ r` is a single binomial coefficient.
  have test (w r : ℕ) (lt : r < p ^ a) :
      ((p ^ a - 1 - r + w).choose (p ^ a - 1) : ZMod p) = if w % p ^ a = r then 1 else 0 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (Choose.choose_modEq_choose_mod_pow (a := a) (by omega)), ← Nat.add_mod_mod]
    have := Nat.mod_lt w pos
    generalize w % p ^ a = w at *
    rcases lt_trichotomy w r with h | h | h
    · rw [Nat.mod_eq_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), ite_eq_right h.ne, Nat.cast_zero]
    · rw [Nat.mod_eq_of_lt (by omega), show p ^ a - 1 - r + w = p ^ a - 1 by omega]; simp [h]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), ite_eq_right h.ne',
        Nat.cast_zero]
  refine (HasDegreeLEIn.sum (I := range (p ^ a)) fun r _ =>
    (degree_choose (p ^ a - 1 - r) (fun _ => 1) univ _).const_mul (g r)).congr fun x => ?_
  rw [sum_congr rfl fun r hr => by rw [test _ r (mem_range.1 hr)]]
  simp [← weight_eq_sum, hg, Nat.mod_lt _ pos]

theorem sigma_eq_choose (D : ℕ) (x : ι → Bool) : sigma D x = (weight x).choose D := by
  rw [sigma, MvPolynomial.eval_cubePoint_esymm, weight_eq_card]

/-- Only the coefficients modulo `2E` matter to the digit worth `E`, so we may take them to be natural numbers. -/
theorem digit_eq_choose (a : ℕ) (c₀ : ℤ) (c : ι → ℤ) (x : ι → Bool) :
    digit (2 ^ a) (c₀ + ∑ i, c i * bit (x i)) =
      ((c₀ : ZMod (2 * 2 ^ a)).val + ∑ i, (c i : ZMod (2 * 2 ^ a)).val * bit (x i)).choose (2 ^ a) := by
  rw [choose_eq_digit]
  exact digit_congr (Nat.two_pow_pos a) (by rw [Int.cast_natCast]; push_cast [ZMod.natCast_zmod_val]; simp)

/-- **Lemma 3.2.** The digit of a weighted count that is worth `E = 2ᵃ` has degree at most `E`. -/
theorem degree_digit (a : ℕ) (c₀ : ℤ) (c : ι → ℤ) :
    HasCubeDegreeLE (fun x => digit (2 ^ a) (c₀ + ∑ i, c i * bit (x i))) (2 ^ a) :=
  (degree_choose _ _ _ _).congr fun x => (digit_eq_choose a c₀ c x).symm

/-- **Lemma 3.2, second claim.** If the coefficients `c i` are odd, this digit is `σ_E` plus terms of lower degree. -/
theorem degree_digit_sub_sigma (a : ℕ) (c₀ : ℤ) {c : ι → ℤ} (odd : ∀ i, Odd (c i)) :
    HasCubeDegreeLE (fun x => digit (2 ^ a) (c₀ + ∑ i, c i * bit (x i)) - sigma (2 ^ a) x) (2 ^ a - 1) := by
  have odd' (i) : Odd (c i : ZMod (2 * 2 ^ a)).val := by
    rw [← Int.odd_coe_nat, ZMod.val_intCast, Int.odd_iff, Int.emod_emod_of_dvd _ (by simp), ← Int.odd_iff]
    exact odd i
  choose m hm using odd'
  simp only [digit_eq_choose, sigma_eq_choose, hm]
  generalize (c₀ : ZMod (2 * 2 ^ a)).val = m₀
  generalize 2 ^ a = E
  -- The count is `M + |x|`, where `M` has even coefficients. By Lucas's theorem, `C(M, j)` has degree only `j / 2`.
  let M (x : ι → Bool) := m₀ + 2 * ∑ i, m i * bit (x i)
  have even (j : ℕ) : HasCubeDegreeLE (fun x => ((M x).choose j : ZMod 2)) (j / 2) :=
    ((degree_choose (m₀ / 2) m univ (j / 2)).const_mul ((m₀ % 2).choose (j % 2) : ZMod 2)).congr fun x => by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := M x))]
      simp [M, Nat.add_mul_div_left]
  refine (HasDegreeLEIn.sum (I := range E) fun j hj =>
    ((even (j + 1)).mul (degree_choose 0 (fun _ => 1) univ (E - (j + 1)))).mono (by grind)).congr fun x => ?_
  rw [show m₀ + ∑ i, (2 * m i + 1) * bit (x i) = M x + weight x by
    simp [M, weight_eq_sum, add_mul, sum_add_distrib, mul_sum, mul_assoc, add_assoc],
    Nat.add_choose_eq_sum_range (M x), sum_range_succ']
  simp [weight_eq_sum]

end ModThree
