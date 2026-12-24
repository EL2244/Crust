import PolynomialFactoring.Arithmetic.Zeros

/-!
# Polynomials from power sums

Power sums are easy to compute for a set that is built from others. This file leads back from them to polynomials, by
Newton's identities, and removes repeated roots.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Lagrange Classical

/-- The characteristic is not among `1, …, n`, so that one can count up to `n` in the field. -/
def CountsTo (K : Type) [Field K] (n : ℕ) : Prop := ∀ r : ℕ, 0 < r → r ≤ n → (r : K) ≠ 0

section Identities

variable {K σ : Type} [Field K] {S : Finset σ} {f φ : σ → K} {m n i j : ℕ}

theorem CountsTo.mono (h : CountsTo K n) (le : m ≤ n) : CountsTo K m := fun r pos hr => h r pos (hr.trans le)

theorem CountsTo.cast_inj (h : CountsTo K n) (hi : i ≤ n) (hj : j ≤ n) : (i : K) = j ↔ i = j := by
  have le {i j : ℕ} (hj : j ≤ n) (eq : (i : K) = j) : j ≤ i :=
    not_lt.1 fun lt => h (j - i) (by omega) (by omega) (by rw [Nat.cast_sub lt.le, eq, sub_self])
  exact ⟨fun eq => le_antisymm (le hi eq.symm) (le hj eq), congrArg _⟩

/-- In a prime field in which one cannot count to `N`, every element is among `0, …, N`. -/
theorem exists_cast_eq_of_not_countsTo [Finite K] (prime : (Nat.card K).Prime) {N : ℕ}
    (small : ¬CountsTo K N) (x : K) : ∃ i ≤ N, (i : K) = x := by
  have := Fintype.ofFinite K
  have := Fact.mk prime
  let φ := ZMod.ringEquivOfPrime K prime Nat.card_eq_fintype_card.symm
  obtain ⟨y, rfl⟩ := φ.surjective x
  refine ⟨y.val, not_lt.1 fun lt => small fun r pos le zero => ?_, by rw [← map_natCast φ, ZMod.natCast_zmod_val]⟩
  rw [← map_natCast φ, map_eq_zero_iff φ φ.injective, ZMod.natCast_eq_zero_iff] at zero
  exact (Nat.le_of_dvd pos zero).not_gt (le.trans_lt (lt.trans y.val_lt))

/-- The numerator of the rational function `∑ φ u / (X - f u)`. Its denominator is `nodal S f = ∏ (X - f u)`. -/
def numerator (S : Finset σ) (f φ : σ → K) : K[X] := ∑ u ∈ S, C (φ u) * nodal (S.erase u) f

theorem natDegree_numerator_le : (numerator S f φ).natDegree ≤ #S :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le ..).trans (natDegree_nodal.trans_le card_erase_le)

/-- The numerator follows from the denominator and the sums of `φ` against the powers of `f`. -/
theorem coeff_numerator :
    (numerator S f φ).coeff i = ∑ j ∈ range #S, (nodal S f).coeff (i + j + 1) * ∑ u ∈ S, φ u * f u ^ j := by
  simp only [numerator, finsetSum_coeff, coeff_C_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have expand (n : ℕ) : φ u * (nodal (S.erase u) f).coeff i = ∑ j ∈ range n,
      (nodal S f).coeff (i + j + 1) * (φ u * f u ^ j) + (nodal (S.erase u) f).coeff (i + n) * (φ u * f u ^ n) := by
    induction n with
    | zero => simp [mul_comm]
    | succ n ih =>
      rw [ih, sum_range_succ, nodal_eq_mul_nodal_erase hu]
      simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, ← add_assoc]
      ring
  rw [expand #S, coeff_eq_zero_of_natDegree_lt (n := i + #S), zero_mul, add_zero]
  exact natDegree_nodal.trans_lt ((card_erase_lt_of_mem hu).trans_le (Nat.le_add_left ..))

theorem eval_numerator {u : σ} (hu : u ∈ S) : (numerator S f φ).eval (f u) = φ u * ∏ v ∈ S.erase u, (f u - f v) := by
  rw [numerator, eval_finsetSum, sum_eq_single_of_mem u hu, eval_mul, eval_C, eval_nodal]
  intro v _ ne
  rw [eval_mul, eval_nodal_at_node (mem_erase.2 ⟨ne.symm, hu⟩), mul_zero]

/-- Newton's identities. -/
theorem newton_identity : ((i : K) - #S) * (nodal S f).coeff i = (numerator S f f).coeff i := by
  have : X * derivative (nodal S f) = ∑ _u ∈ S, nodal S f + numerator S f f := by
    rw [derivative_nodal, numerator, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u hu => by rw [nodal_eq_mul_nodal_erase hu]; ring
  have left : (X * derivative (nodal S f)).coeff i = i * (nodal S f).coeff i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]
  rw [this, coeff_add, finsetSum_coeff, sum_const, nsmul_eq_mul] at left
  linear_combination -left

/-- The first `t + 1` coefficients of the monic polynomial of degree `d` whose roots have the power sums `p`. -/
def leadingPart (d : ℕ) (p : ℕ → K) : ℕ → K[X]
  | 0 => 1
  | t + 1 => X * leadingPart d p t - C (((t + 1 : ℕ) : K)⁻¹ * ∑ j ∈ range d, (leadingPart d p t).coeff j * p (j + 1))

theorem coeff_leadingPart (counts : CountsTo K #S) {t : ℕ} (total : i + t = #S) :
    (leadingPart #S (fun j => ∑ u ∈ S, f u ^ j) t).coeff j = (nodal S f).coeff (i + j) := by
  induction t generalizing i j with
  | zero =>
    obtain rfl : i = (nodal S f).natDegree := total.trans natDegree_nodal.symm
    cases j with
    | zero => exact coeff_one_zero.trans nodal_monic.symm
    | succ j => rw [coeff_eq_zero_of_natDegree_lt (by simp [leadingPart]), coeff_eq_zero_of_natDegree_lt (by omega)]
  | succ t ih =>
    have ih := fun j => ih (i := i + 1) (j := j) (by omega)
    rw [leadingPart, coeff_sub, coeff_C]
    cases j with
    | succ j => rw [coeff_X_mul, ih, ite_eq_right (by omega), sub_zero, Nat.add_right_comm, Nat.add_assoc]
    | zero =>
      have identity := newton_identity (S := S) (f := f) (i := i)
      simp only [coeff_numerator, ← pow_succ'] at identity
      simp only [ih, Nat.add_right_comm i 1, ← identity, coeff_X_mul_zero, ite_true]
      rw [show (i : K) - #S = -(t + 1 : ℕ) by rw [← total]; push_cast; ring, neg_mul, mul_neg,
        inv_mul_cancel_left₀ (counts _ (by omega) (by omega)), zero_sub, neg_neg, add_zero]

end Identities

variable {α : Type} {e : α → Tree} {K σ : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)] {S : ∀ a, Finset (σ a)}
  {f : ∀ a, σ a → K a}

theorem PDec.countsTo {n : α → ℕ} (hK : Effective e K) (hn : PTime e n) : PDec e fun a => CountsTo (K a) (n a) :=
  .congr (p := fun a => ∀ r : ℕ, r ≤ n a → 0 < r → (r : K a) ≠ 0) (by effective) fun _ =>
    forall_congr' fun _ => imp.swap

/-- A monic polynomial is computed from the power sums of its roots. -/
theorem ptime_nodal (hK : Effective e K) (counts : ∀ a, CountsTo (K a) #(S a)) (card : PTime e fun a => #(S a))
    (sums : PTime (ext e fun _ => ℕ) fun p => ∑ u ∈ S p.1, f p.1 u ^ p.2) : PTime e fun a => nodal (S a) (f a) := by
  have loop (d : α → ℕ) (p : ∀ a, ℕ → K a) (hd : PTime e d) (hp : PTime (ext e fun _ => ℕ) fun x => p x.1 x.2)
      (le : ∀ a, ∀ t ≤ d a, (leadingPart (d a) (p a) t).natDegree ≤ d a) :
      PTime e fun a => leadingPart (d a) (p a) (d a) :=
    PTime.recursion (σ := fun a => leadingPart (d a) (p a))
      (fun a t g => X * g - C (((t + 1 : ℕ) : K a)⁻¹ * ∑ j ∈ range (d a), g.coeff j * p a (j + 1)))
      (fun _ _ => rfl) (SmallIf.natDegree_le hK hd.pbound) le hd (PTime.onePolynomial hK) (by effective)
  refine (loop _ (fun a j => ∑ u ∈ S a, f a u ^ j) card sums fun a t le => ?_).congr fun a => ?_
  · refine natDegree_le_iff_coeff_eq_zero.2 fun j lt => ?_
    rw [coeff_leadingPart (counts a) (Nat.sub_add_cancel le), coeff_eq_zero_of_natDegree_lt]
    exact natDegree_nodal.trans_lt (Nat.lt_add_left _ lt)
  · ext j
    rw [coeff_leadingPart (counts a) (zero_add _), zero_add]

/-- Repeated roots can be removed. -/
theorem ptime_vanishing_image (hK : Effective e K) (h : PTime e fun a => nodal (S a) (f a)) :
    PTime e fun a => vanishing ((S a).image (f a)) :=
  have (a : α) := @Fintype.ofFinite _ (hK.finite a)
  (PTime.vanishingZeros hK h).congr fun a => congrArg vanishing <| Finset.ext fun x => by
    rw [mem_zeros, and_iff_right nodal_ne_zero]
    simp only [mem_image, eval_nodal, prod_eq_zero_iff, sub_eq_zero, eq_comm (a := x)]

/-- A number is found from its image in the field by trying the possibilities. -/
theorem ptime_of_cast {m n : α → ℕ} (hK : Effective e K) (hn : PTime e n) (counts : ∀ a, CountsTo (K a) (n a))
    (le : ∀ a, m a ≤ n a) (h : PTime e fun a => (m a : K a)) : PTime e m := by
  have search (c : ∀ a, K a) (hc : PTime e c) :
      PTime e fun a => ∑ i ∈ (range (n a + 1)).filter (fun i : ℕ => (i : K a) = c a), i := by effective
  refine (search _ h).congr fun a => (sum_eq_single_of_mem (f := fun i => i) (m a) ?_ fun i hi ne => ?_).symm
  · simpa [Nat.lt_succ_iff] using le a
  · simp only [mem_filter, mem_range, Nat.lt_succ_iff] at hi
    exact absurd (((counts a).cast_inj hi.1 (le a)).1 hi.2) ne

end PolynomialFactoring
