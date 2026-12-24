import RandomizedEncodings.Filter.Matching
import RandomizedEncodings.Stacking.Design

/-!
# The rank of the filter, from a weak design

The base is `q = A * θ`. Each of our monomials splits every digit `q - 1` into a low part `θ - 1`, which goes to the
variable `none`, and a high part `q - θ`, which goes to one of the other variables. The low parts rarely cause a carry.
Each high part avoids one only with probability `1 / A`, so a single monomial multiplies without carry on a fraction of
about `1 / A ^ j` of the basis. We take `A ^ j / 8` monomials that overlap little, by the same design as was used to
stack tables (Lemma 8.6). Their isolated edges cover a constant fraction of the basis.

This replaces the paragraph "The rank" in the proof of Lemma 10.4. No symmetric chains, generic coefficients or
extension field are needed.
-/

noncomputable section

namespace RandomizedEncodings.PowerFilter

open Finset

variable {G : Type} [Fintype G] [DecidableEq G] {A θ j : ℕ}

/-- The digits of the monomial that hands the high part of the digit `d` to the variable `g d`. -/
def exponents (A θ : ℕ) (g : Fin j → G) (s : Option G × Fin j) : ℕ :=
  s.1.elim (θ - 1) fun v => if v = g s.2 then A * θ - θ else 0

theorem sum_exponents (hA : 1 ≤ A) (hθ : 1 ≤ θ) (g : Fin j → G) : ∑ s, exponents A θ g s = j * (A * θ - 1) := by
  have digit (d : Fin j) : ∑ v, exponents A θ g (v, d) = A * θ - 1 := by
    have := Nat.mul_le_mul_right θ hA
    simp only [Fintype.sum_option, exponents, Option.elim, Fintype.sum_ite_eq']
    omega
  rw [Fintype.sum_prod_type_right]
  simp only [digit, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Each digit in which two monomials agree multiplies their overlap by `A`. -/
theorem overlap_exponents (hA : 1 ≤ A) (g g' : Fin j → G) :
    overlap (A * θ) (exponents A θ g) (exponents A θ g') * (A * A) ^ j =
      ((A * θ - (θ - 1)) * (A * θ) ^ Fintype.card G) ^ j * A ^ #{d | g d = g' d} := by
  have room : A * θ - (A * θ - θ) = θ := Nat.sub_sub_self (Nat.le_mul_of_pos_left θ hA)
  have entry (d : Fin j) (v : G) :
      (A * θ - max (exponents A θ g (some v, d)) (exponents A θ g' (some v, d))) *
        ((if v = g d then A else 1) * (if v = g' d then A else 1)) =
      A * θ * if v = g d then (if g d = g' d then A else 1) else 1 := by
    simp only [exponents, Option.elim]
    generalize g d = a, g' d = b
    by_cases ha : v = a <;> by_cases hb : v = b
    · simp only [ite_eq_left ha, ite_eq_left hb, ite_eq_left (ha ▸ hb : a = b), max_self, room]; ring
    · simp only [ite_eq_left ha, ite_eq_right hb, ite_eq_right (ha ▸ hb : ¬a = b), Nat.max_zero, room]; ring
    · simp only [ite_eq_right ha, ite_eq_left hb, Nat.zero_max, room]; ring
    · simp only [ite_eq_right ha, ite_eq_right hb, max_self, Nat.sub_zero, mul_one]
  have digit (d : Fin j) : (∏ v, (A * θ - max (exponents A θ g (v, d)) (exponents A θ g' (v, d)))) * (A * A) =
      (A * θ - (θ - 1)) * (A * θ) ^ Fintype.card G * if g d = g' d then A else 1 := by
    have all := prod_congr (s₁ := univ) rfl fun v _ => entry d v
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib (f := fun _ => A * θ)] at all
    simp only [Fintype.prod_ite_eq', prod_const, card_univ] at all
    rw [Fintype.prod_option, mul_assoc, all, mul_assoc]
    simp only [exponents, Option.elim, max_self]
  have all := prod_congr (s₁ := univ) rfl fun d _ => digit d
  rw [prod_mul_distrib, prod_mul_distrib (f := fun _ => (A * θ - (θ - 1)) * (A * θ) ^ Fintype.card G),
    ← prod_filter] at all
  rw [overlap, Fintype.prod_prod_type_right]
  simpa only [prod_const, card_univ, Fintype.card_fin] using all

/-- Adding `δ` to each of `j` digits causes no carry on at least half of all numbers, if `2 j δ ≤ q`. -/
theorem pow_le_two_mul_sub_pow {q δ : ℕ} (hδ : δ ≤ q) (h : 2 * j * δ ≤ q) : q ^ j ≤ 2 * (q - δ) ^ j := by
  obtain _ | j := j
  · simp
  have bernoulli := pow_add_mul_le_add_pow (a := (q : ℤ)) (b := -δ) (by omega) (by omega) (j + 1)
  rw [Nat.add_sub_cancel] at bernoulli
  zify [hδ] at h bernoulli ⊢
  linear_combination 2 * bernoulli + q ^ j * h

/-- The isolated edges of the monomials of a design cover a fraction `1 / 32` of the basis. -/
theorem exists_many_isolated (hA : 1 ≤ A) (hθ : 1 ≤ θ) (hj : 1 ≤ j) (h8 : 8 ∣ A ^ j) (hlow : 2 * j * (θ - 1) ≤ A * θ) :
    ∃ (M : ℕ) (g : Fin M → Fin j → Fin (2 * A * j)) (E : Finset (Σ _ : Fin M, Option (Fin (2 * A * j)) × Fin j → ℕ)),
      ((A * θ) ^ j) ^ (2 * A * j + 1) ≤ 32 * #E ∧
      ∀ x ∈ E, IsIsolated (A * θ) (fun i => exponents A θ (g i)) x.1 x.2 := by
  obtain ⟨M, hM⟩ := h8
  have hMpos : 0 < M := by have := Nat.pow_pos (n := j) hA; omega
  obtain ⟨g, hg⟩ := exists_design A j M hA hj
  have key (i i' : Fin M) := overlap_exponents (θ := θ) hA (g i) (g i')
  have hN : ((A * θ) ^ j) ^ (2 * A * j + 1) ≤ 2 * ((A * θ - (θ - 1)) * (A * θ) ^ (2 * A * j)) ^ j := by
    have := Nat.le_mul_of_pos_left θ hA
    rw [mul_pow (A * θ - (θ - 1)), pow_succ', ← mul_assoc 2 (_ ^ j), pow_right_comm]
    exact Nat.mul_le_mul_right _ (pow_le_two_mul_sub_pow (by omega) hlow)
  rw [Fintype.card_fin, mul_pow A A, hM] at key
  generalize ((A * θ - (θ - 1)) * (A * θ) ^ (2 * A * j)) ^ j = N at key hN
  have own (i : Fin M) : overlap (A * θ) (exponents A θ (g i)) (exponents A θ (g i)) * (8 * M) = N := by
    refine Nat.eq_of_mul_eq_mul_right (m := 8 * M) (by omega) ?_
    rw [mul_assoc, key]
    simp [hM]
  have others (i : Fin M) : 4 * ∑ i' ∈ univ.erase i, overlap (A * θ) (exponents A θ (g i)) (exponents A θ (g i')) ≤
      overlap (A * θ) (exponents A θ (g i)) (exponents A θ (g i)) := by
    have total := Nat.mul_le_mul_left N (hg i)
    rw [mul_sum, ← sum_congr rfl fun i' _ => key i i', ← sum_mul, ← own i] at total
    exact Nat.le_of_mul_le_mul_right (c := M * M) (by linarith) (by positivity)
  choose E hcard hE using fun i => exists_isolated (q := A * θ) (fun i => exponents A θ (g i)) i (others i)
  refine ⟨M, g, univ.sigma E, hN.trans ?_, fun x hx => hE _ _ (mem_sigma.1 hx).2⟩
  have each (i : Fin M) : N ≤ #(E i) * (16 * M) := by
    linarith [own i, Nat.mul_le_mul_right (8 * M) (hcard i)]
  have total := sum_le_sum fun i (_ : i ∈ univ) => each i
  rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at total
  rw [card_sigma]
  exact Nat.le_of_mul_le_mul_right (c := M) (by linarith) hMpos

end RandomizedEncodings.PowerFilter
