import Shared.Algebra.Fields.Trace
import Shared.Algebra.Polynomial.Lagrange
import Shared.Algebra.Polynomial.Roots

/-!
# The trace of a polynomial of odd degree is nearly unbiased

Let `f` have odd degree `d` over the field with `q = 2 ^ m` elements. The bound of Carlitz and Uchiyama says that `Tr f(x)`
takes each of its two values `q / 2 + O(d √q)` times. We prove this, with a poor constant, by Stepanov's method.

Split the `m` terms `f + f² + f⁴ + ⋯` of the trace into two halves. The second half is a Frobenius power of a polynomial `T`
of degree about `d √q`. So where the trace has a given value, that power of `T` again has degree about `d √q`. This lets us
write down many polynomials that are independent but whose Frobenius powers, on those points, are not.
-/

noncomputable section

namespace RandomShortening.BCH

open Finset Module Polynomial

variable {K ι : Type} [Field K] [Fintype ι]

/-- A nontrivial combination of polynomials of different degrees has the degree of one of them. -/
theorem exists_degree_sum_eq {P : ι → K[X]} (nonzero : ∀ i, P i ≠ 0)
    (distinct : Function.Injective fun i => (P i).natDegree) {c : ι → K} (hc : c ≠ 0) :
    ∃ i, (∑ j, C (c j) * P j).degree = (P i).degree := by
  classical
  have term (i) (hi : i ∈ ({i | c i ≠ 0} : Finset ι)) : (C (c i) * P i).degree = (P i).degree :=
    degree_C_mul (mem_filter.1 hi).2
  rw [← sum_filter_of_ne (p := (c · ≠ 0)) fun i _ ne zero => ne (by simp [zero]), degree_sum_eq_of_disjoint,
    sup_congr rfl term]
  · exact (exists_mem_eq_sup _ ((Function.ne_iff.1 hc).imp fun _ => by simp) _).imp fun _ => And.right
  · exact fun i hi j hj ne same =>
      ne (distinct (natDegree_eq_of_degree_eq ((term i hi.1).symm.trans (Eq.trans same (term j hj.1)))))

variable [Fintype K]

/-- **Stepanov's method.** The polynomials `P i` have different degrees, at most `N`. On `S`, an automorphism takes
their values to those of polynomials `P' i` whose degrees are so low that they must be dependent. Then a combination of
the `P i` vanishes on `S`, so `S` has at most `N` points. -/
theorem card_le_of_conjugates (φ : K →+* K) (S : Finset K) (P P' : ι → K[X]) {N n : ℕ} (nonzero : ∀ i, P i ≠ 0)
    (distinct : Function.Injective fun i => (P i).natDegree) (high : ∀ i, (P i).natDegree ≤ N)
    (low : ∀ i, (P' i).natDegree < n) (many : n < Fintype.card ι)
    (conjugate : ∀ x ∈ S, ∀ i, φ ((P i).eval x) = (P' i).eval x) : #S ≤ N := by
  let v (i : ι) : degreeLT K n := ⟨P' i, mem_degreeLT_of_natDegree_lt (low i)⟩
  obtain ⟨c', relation, j, hj⟩ := Fintype.not_linearIndependent_iff.1 fun independent : LinearIndependent K v =>
    many.not_ge (independent.fintype_card_le_finrank.trans_eq (finrank_degreeLT K n))
  choose c hc using fun i => Finite.surjective_of_injective φ.injective (c' i)
  obtain ⟨i, degree⟩ := exists_degree_sum_eq nonzero distinct (c := c) fun zero => hj (by simp [← hc, zero])
  refine (card_le_natDegree_of_eval_eq_zero (fun zero => nonzero i ?_) fun x hx => φ.injective ?_).trans
    ((natDegree_eq_of_degree_eq degree).trans_le (high i))
  · rw [← degree_eq_bot, ← degree, zero, degree_zero]
  · simpa [eval_finsetSum, conjugate x hx, hc, v] using congrArg (fun g : degreeLT K n => g.1.eval x) relation

/-- The first `s + 1` terms of the trace of `f`. -/
def partialTrace (f : K[X]) (s : ℕ) : K[X] := ∑ i ∈ range (s + 1), f ^ 2 ^ i

omit [Fintype K] in
theorem natDegree_partialTrace {f : K[X]} (pos : 0 < f.natDegree) (s : ℕ) :
    (partialTrace f s).natDegree = 2 ^ s * f.natDegree := by
  induction s with
  | zero => simp [partialTrace]
  | succ s ih =>
    rw [partialTrace, sum_range_succ, natDegree_add_eq_right_of_natDegree_lt, natDegree_pow]
    rw [natDegree_pow]
    exact ih.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right one_lt_two s.lt_succ_self) pos)

variable [Algebra (ZMod 2) K] {s t : ℕ}

/-- The two halves of the trace. -/
theorem trace_eq_halves [CharP K 2] (dim : finrank (ZMod 2) K = t + 1 + (s + 1)) (f : K[X]) (x : K) :
    algebraMap _ K (Algebra.trace (ZMod 2) K (f.eval x)) =
      (partialTrace f t).eval x + iterateFrobenius K 2 (t + 1) ((partialTrace f s).eval x) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, dim, sum_range_add, Nat.card_zmod]
  simp only [partialTrace, eval_finsetSum, eval_pow, map_sum, map_pow]
  simp only [iterateFrobenius_def, ← pow_mul, ← pow_add]

/-- The auxiliary polynomials are `X ^ (a + 2 h i) * T ^ e`, where `h = 2 ^ s`, `a < h` and `e ≤ 1`. Their degrees
`a + h (2 i + e d)` are different because `d` is odd. -/
theorem card_trace_eq_le_of_halves (dim : finrank (ZMod 2) K = t + 1 + (s + 1)) (le : t ≤ s) {f : K[X]}
    (odd : f.natDegree % 2 = 1) (b : ZMod 2) :
    #{x : K | Algebra.trace (ZMod 2) K (f.eval x) = b} ≤ 2 ^ s * (2 * 2 ^ t + 7 * f.natDegree) := by
  have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have pos : 0 < f.natDegree := by omega
  have degree_T := natDegree_partialTrace pos
  have T_ne : partialTrace f s ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [degree_T]; positivity)
  generalize f.natDegree = d at *
  have degree (a i e : ℕ) : (X ^ (a + 2 ^ (s + 1) * i) * partialTrace f s ^ e).natDegree = a + 2 ^ s * (2 * i + e * d) := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ T_ne), natDegree_X_pow, natDegree_pow, degree_T]
    ring
  refine card_le_of_conjugates (ι := Fin (2 ^ s) × Fin (2 ^ t + 3 * d) × Fin 2) (iterateFrobenius K 2 (t + 1)) _
    (fun (a, i, e) => X ^ (a + 2 ^ (s + 1) * i : ℕ) * partialTrace f s ^ (e : ℕ))
    (fun (a, i, e) => X ^ (2 ^ (t + 1) * a + i : ℕ) * (C (algebraMap _ K b) - partialTrace f t) ^ (e : ℕ))
    (n := 2 ^ (t + 1) * 2 ^ s + (2 ^ t + 3 * d) + 1 * (2 ^ t * d))
    (fun _ => mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ T_ne)) ?distinct ?high ?low ?many ?conjugate
  case distinct =>
    rintro ⟨a, i, e⟩ ⟨a', i', e'⟩ same
    simp only [degree] at same
    obtain rfl : a = a' := Fin.ext <| by
      rw [← Nat.mod_eq_of_lt a.2, ← Nat.add_mul_mod_self_left, same, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a'.2]
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) (Nat.add_left_cancel same)
    fin_cases e <;> fin_cases e' <;> simp [Fin.ext_iff] at this ⊢ <;> omega
  case high =>
    rintro ⟨a, i, e⟩
    have := Nat.mul_le_mul_right d e.is_le
    have := Nat.mul_le_mul_left (2 ^ s) (by omega : 2 * i.val + e.val * d + 1 ≤ 2 * 2 ^ t + 7 * d)
    exact (degree _ _ _).trans_le (by linarith [a.2])
  case low =>
    rintro ⟨a, i, e⟩
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow, natDegree_pow, ← natDegree_neg, neg_sub, natDegree_sub_C, degree_T]
    exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ a.2.le) i.2)
      (Nat.mul_le_mul_right _ e.is_le)
  case many =>
    have shorter : 2 ^ t ≤ 2 ^ s := Nat.pow_le_pow_right two_pos le
    simp only [Fintype.card_prod, Fintype.card_fin, pow_succ]
    linarith [Nat.mul_le_mul_right d shorter, Nat.le_mul_of_pos_right (2 ^ s) pos,
      Nat.le_mul_of_pos_left d (Nat.two_pow_pos s)]
  case conjugate =>
    rintro x hx ⟨a, i, e⟩
    have halves := trace_eq_halves dim f x
    rw [(mem_filter.1 hx).2, ← sub_eq_iff_eq_add'] at halves
    have fermat : (x ^ 2 ^ (t + 1)) ^ 2 ^ (s + 1) = x := by
      rw [← pow_mul, ← pow_add, ← dim]
      simpa using FiniteField.pow_card_pow_finrank (ZMod 2) K x
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, map_mul, map_pow, halves]
    rw [iterateFrobenius_def 2 _ x, pow_add _ (a : ℕ), pow_mul, fermat, pow_add x, pow_mul]

/-- **The Carlitz–Uchiyama bound**, up to the constant. -/
theorem card_trace_eq_le (large : 2 ≤ finrank (ZMod 2) K) {f : K[X]} (odd : f.natDegree % 2 = 1) (b : ZMod 2) :
    #{x : K | Algebra.trace (ZMod 2) K (f.eval x) = b} ≤ Fintype.card K / 2 + 7 * f.natDegree * √(Fintype.card K) := by
  obtain ⟨s, t, dim, le, le'⟩ : ∃ s t, finrank (ZMod 2) K = t + 1 + (s + 1) ∧ t ≤ s ∧ s ≤ t + 1 :=
    ⟨(finrank (ZMod 2) K - 1) / 2, finrank (ZMod 2) K / 2 - 1, by omega⟩
  have card : (Fintype.card K : ℝ) = 2 ^ (t + 1 + (s + 1)) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, dim, Nat.cast_pow, Nat.cast_ofNat]
  have root : 2 ^ s ≤ √(Fintype.card K) := Real.le_sqrt_of_sq_le <| by
    rw [card, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  calc _ ≤ ((2 ^ s * (2 * 2 ^ t + 7 * f.natDegree) : ℕ) : ℝ) := Nat.cast_le.2 (card_trace_eq_le_of_halves dim le odd b)
    _ = Fintype.card K / 2 + 7 * f.natDegree * 2 ^ s := by rw [card]; push_cast; ring
    _ ≤ _ := by gcongr

end RandomShortening.BCH
