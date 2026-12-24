import ThresholdCircuits.Polynomial.Symmetric
import ThresholdCircuits.Polynomial.Statement

/-!
# The tensors on which the polynomial must vanish

The polynomial has degree at most `m` in the direction `B` if, for all `j > m`, it vanishes on the coefficient of
`u ^ j` in the `N`-th power of `A + u B`. We need this for all complex `A` and all thin complex `B`, but networks have
integer entries. The paper therefore takes the coefficients of monomials in the entries. We let the entries run through
the integers from `0` to `2 N` instead, since a polynomial of degree `2 N` that vanishes on this grid is zero.
-/

noncomputable section

namespace ThresholdCircuits.Auxiliary

open Finset

variable {O L L' R R' : Type} [CommRing R] [CommRing R'] {N j r : ℕ}

/-- The coefficient of `u ^ j` in `power N (A + u • B)`: choose `j` of the copies to be `B`, in all possible ways. -/
def mixed (N j : ℕ) (A B : O → R) : Tensor N O R :=
  fun o => ∑ b : Bits N with #{i | b i} = j, ∏ i, if b i then B (o i) else A (o i)

theorem power_add_smul (A B : O → R) (u : R) (o : Fin N → O) :
    power N (fun o => A o + u * B o) o = ∑ j ∈ range (N + 1), u ^ j * mixed N j A B o := by
  calc ∏ i, (A (o i) + u * B (o i))
      = ∏ i, ∑ b : Bool, (if b then u else 1) * if b then B (o i) else A (o i) := by simp [add_comm]
    _ = ∑ b : Bits N, u ^ #{i | b i} * ∏ i, if b i then B (o i) else A (o i) := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun b _ => by rw [prod_mul_distrib, ← prod_filter, prod_const]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (g := fun b : Bits N => #{i | b i}) (t := range (N + 1))
        fun b _ => mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans (Fintype.card_fin N).le))]
      simp only [mixed, mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2]

theorem isSymmetric_mixed (A B : O → R) : IsSymmetric (mixed N j A B) := by
  intro π o
  simp only [mixed, sum_filter, card_filter]
  refine (Fintype.sum_equiv (π.symm.arrowCongr (.refl Bool)) _ _ fun b => ?_).symm
  rw [← Equiv.sum_comp π, ← Equiv.prod_comp π]
  rfl

theorem abs_mixed_le {A B : O → ℤ} {K : ℤ} (hK : 0 ≤ K) (hA : ∀ o, |A o| ≤ K) (hB : ∀ o, |B o| ≤ K) (o : Fin N → O) :
    |mixed N j A B o| ≤ (2 * K) ^ N := by
  have term (b : Bits N) : |∏ i, if b i then B (o i) else A (o i)| ≤ K ^ N := by
    rw [abs_prod]
    exact (prod_le_prod₀ (g := fun _ => K) (fun _ _ => abs_nonneg _) fun i _ => by split_ifs <;> simp [hA, hB]).trans
      (by simp)
  calc |mixed N j A B o| ≤ ∑ b : Bits N with #{i | b i} = j, K ^ N :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => term b)
    _ ≤ ∑ _b : Bits N, K ^ N := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pow_nonneg hK N
    _ = (2 * K) ^ N := by simp [mul_pow]

/-- A sum of `r` products of a function of the `left` part of the index and a function of its `right` part. For one way
of dividing the index this is a matrix of rank `r`, and for another it is an operator of Schmidt rank `r`. -/
def thin (left : O → L) (right : O → L') (f : Fin r × L → R) (g : Fin r × L' → R) (o : O) : R :=
  ∑ s, f (s, left o) * g (s, right o)

variable [Fintype O] {F : Tensor N O ℤ}

theorem map_pairing_mixed (φ : R →+* R') (A B : O → R) :
    φ (pairing F (mixed N j A B)) = pairing F (mixed N j (fun o => φ (A o)) fun o => φ (B o)) := by
  simp only [pairing, mixed, map_sum, map_mul, map_intCast, map_prod, apply_ite φ]

/-- If the high coefficients vanish, then the degree is low. -/
theorem degreeAlongAtMost_of_mixed {B : O → ℂ} {m : ℕ} (h : ∀ j > m, j ≤ N → ∀ A, pairing F (mixed N j A B) = 0) :
    DegreeAlongAtMost (fun A => pairing F (power N A)) B m := by
  intro A
  refine ⟨∑ j ∈ range (N + 1), .C (pairing F (mixed N j A B)) * .X ^ j,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_, fun u => ?_⟩
  · rcases le_or_gt j m with low | high
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans low
    · simp [h j high (Nat.le_of_lt_succ (mem_range.1 hj))]
  · show pairing F (power N fun o => A o + u * B o) = _
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, pairing, power_add_smul, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

open MvPolynomial in
theorem totalDegree_pairing_mixed {σ : Type} {A B : O → MvPolynomial σ ℤ} (hA : ∀ o, (A o).totalDegree ≤ 2)
    (hB : ∀ o, (B o).totalDegree ≤ 2) : (pairing F (mixed N j A B)).totalDegree ≤ 2 * N := by
  refine totalDegree_finsetSum_le fun o _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), totalDegree_C, zero_add]
  refine totalDegree_finsetSum_le fun b _ => (totalDegree_finsetProd _ _).trans ?_
  exact (sum_le_sum (g := fun _ => 2) fun i _ => by split_ifs <;> simp [hA, hB]).trans (by simp [mul_comm])

open MvPolynomial in
/-- **Small integer entries suffice.** -/
theorem pairing_mixed_thin_eq_zero {left : O → L} {right : O → L'} [Fintype L] [Fintype L'] (hr : r ≤ N)
    (h : ∀ (A : O → ℤ) (f : Fin r × L → ℤ) (g), (∀ o, |mixed N j A (thin left right f g) o| ≤ (8 * N ^ 3) ^ N) →
      pairing F (mixed N j A (thin left right f g)) = 0)
    (A : O → ℂ) (f : Fin r × L → ℂ) (g : Fin r × L' → ℂ) : pairing F (mixed N j A (thin left right f g)) = 0 := by
  -- Treat all entries of `A`, `f` and `g` as variables.
  let p : MvPolynomial (O ⊕ (Fin r × L) ⊕ (Fin r × L')) ℤ := pairing F
    (mixed N j (fun o => X (.inl o)) (thin left right (fun l => X (.inr (.inl l))) fun l => X (.inr (.inr l))))
  have value {R : Type} [CommRing R] (φ : MvPolynomial (O ⊕ (Fin r × L) ⊕ (Fin r × L')) ℤ →+* R) (x : _ → R)
      (hφ : ∀ v, φ (X v) = x v) : φ p = pairing F
        (mixed N j (fun o => x (.inl o))
          (thin left right (fun l => x (.inr (.inl l))) fun l => x (.inr (.inr l)))) := by
    simp only [p, map_pairing_mixed, thin, map_sum, map_mul, hφ]
    rfl
  have degree : p.totalDegree ≤ 2 * N := totalDegree_pairing_mixed (by simp)
    fun o => totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans (by simp)
  have zero : p = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset p (fun _ => Icc 0 (2 * N : ℤ))
      (fun v => (degreeOf_le_totalDegree p v).trans_lt (by rw [Int.card_Icc]; omega)) fun x hx => ?_
    have small (v) : |x v| ≤ 2 * N := by have := mem_Icc.1 (hx v); rw [abs_le]; omega
    have cube : (N : ℤ) ≤ N ^ 3 := mod_cast Nat.le_self_pow (by omega) N
    refine (value (eval x) x eval_X).trans (h _ _ _ fun o =>
      (abs_mixed_le (K := 4 * N ^ 3) (by positivity) (fun o => (small _).trans (by omega)) (fun o => ?_) o).trans_eq
        (by congr 1; ring))
    calc _ ≤ ∑ _s : Fin r, (2 * N * (2 * N) : ℤ) := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun s _ =>
          (abs_mul _ _).trans_le (mul_le_mul (small _) (small _) (abs_nonneg _) (by positivity))
      _ = r * (2 * N * (2 * N)) := by simp
      _ ≤ N * (2 * N * (2 * N)) := by gcongr
      _ = 4 * N ^ 3 := by ring
  exact (value (eval₂Hom (Int.castRingHom ℂ) (Sum.elim A (Sum.elim f g))) (Sum.elim A (Sum.elim f g))
    fun _ => by simp).symm.trans (by rw [zero, map_zero])

end ThresholdCircuits.Auxiliary
