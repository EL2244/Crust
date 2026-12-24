import PermutedCodes.Tower.Points
import Shared.Algebra.MvPolynomial.Basic

/-!
# Testing identities on power series

An algorithm has to decide whether a polynomial `Φ(x₀, …, x_r)` is the zero function. We expand at the *origin*, a place
where all the coordinates vanish. There each `x_{i+1}` is the fixed point of a contraction that depends on `x_i`, so
iteration writes every coordinate as a power series in `x₀`. A function that is not zero vanishes to an order no higher than
its degree, so a polynomial number of coefficients settles the question.
-/

noncomputable section

namespace PermutedCodes.Tower

open Finset Place

variable {K F R S : Type} [Field K] [Field F] [Algebra K F] [Ring R] [Ring S] {ℓ r : ℕ}

/-- The equation of the tower, written as a fixed-point equation for `y`. -/
def contraction (ℓ : ℕ) (x y : R) : R := x ^ ℓ - y ^ ℓ - (y ^ ℓ + y) * x ^ (ℓ - 1)

/-- The coordinate `x_i` as a series in `t = x₀`, with `n` rounds of iteration for each step of the tower. -/
def series (ℓ n : ℕ) (t : R) (i : ℕ) : R := (fun x => (fun y => contraction ℓ x y)^[n] 0)^[i] t

theorem map_series [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (ℓ n : ℕ) (t : R) (i : ℕ) :
    φ (series ℓ n t i) = series ℓ n (φ t) i := by
  refine Function.Semiconj.iterate_right (f := φ) (fun x => ?_) i t
  rw [Function.Semiconj.iterate_right (f := φ) (gb := contraction ℓ (φ x)) (fun y => by simp [contraction]) n 0, map_zero]

/-! ## The iteration converges -/

/-- `f` and `g` vanish at `P`, and agree there to order `n`. -/
structure Near (P : Place K F) (n : ℤ) (f g : F) : Prop where
  left : f ∈ P.atLeast 1
  right : g ∈ P.atLeast 1
  diff : f - g ∈ P.atLeast n

namespace Near

variable {P : Place K F} {n : ℤ} {x x' y y' : F}

theorem weaken (h : Near P (n + 1) x x') : Near P n x x' := ⟨h.left, h.right, mem_of_le h.diff (by omega)⟩

theorem add (hx : Near P n x x') (hy : Near P n y y') : Near P n (x + y) (x' + y') :=
  ⟨add_mem hx.left hy.left, add_mem hx.right hy.right, add_sub_add_comm x y x' y' ▸ add_mem hx.diff hy.diff⟩

theorem sub (hx : Near P n x x') (hy : Near P n y y') : Near P n (x - y) (x' - y') :=
  ⟨sub_mem hx.left hy.left, sub_mem hx.right hy.right, sub_sub_sub_comm x x' y y' ▸ sub_mem hx.diff hy.diff⟩

/-- A product gains one order. -/
theorem mul (hx : Near P n x x') (hy : Near P n y y') : Near P (n + 1) (x * y) (x' * y') where
  left := mem_of_le (Place.mul_mem hx.left hy.left) (by omega)
  right := mem_of_le (Place.mul_mem hx.right hy.right) (by omega)
  diff := by
    rw [show x * y - x' * y' = (x - x') * y + (y - y') * x' by ring]
    exact add_mem (Place.mul_mem hx.diff hy.left) (Place.mul_mem hy.diff hx.right)

theorem pow (hx : Near P n x x') (k : ℕ) : Near P n (x ^ (k + 1)) (x' ^ (k + 1)) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => simpa only [pow_succ] using (ih.mul hx).weaken

theorem contraction (hℓ : 2 ≤ ℓ) (hx : Near P n x x') (hy : Near P n y y') :
    Near P (n + 1) (contraction ℓ x y) (contraction ℓ x' y') := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have := (((hx.pow k).mul hx).sub ((hy.pow k).mul hy)).sub (((hy.pow (k + 1)).add hy).mul (hx.pow k))
  simp only [← pow_succ] at this
  exact this

/-- Iteration turns an approximation of `x` into one of the `y` that follows it. -/
theorem follower {n : ℕ} (hℓ : 2 ≤ ℓ) (hx : Near P n x x') (h : Follows ℓ x y) (hy : y ∈ P.atLeast 1) :
    Near P n y ((fun y => Tower.contraction ℓ x' y)^[n] 0) := by
  induction n with
  | zero => exact ⟨hy, zero_mem _, by simpa using mem_of_le hy zero_le_one⟩
  | succ n ih =>
    have fixed : Tower.contraction ℓ x y = y := by rw [Tower.contraction, ← h]; ring
    rw [Function.iterate_succ_apply', ← fixed]
    exact contraction hℓ hx.weaken (ih hx.weaken)

end Near

/-! ## Polynomials in functions -/

variable {σ : Type} {P : Place K F}

/-- A polynomial takes arguments that agree to order `n` to values that agree to order `n`. -/
theorem aeval_sub_aeval_mem {n : ℤ} {x y : σ → F} (h : ∀ i, Near P n (x i) (y i)) (Φ : MvPolynomial σ K) :
    MvPolynomial.aeval x Φ - MvPolynomial.aeval y Φ ∈ P.atLeast n := by
  refine (?_ : MvPolynomial.aeval y Φ ∈ P.atLeast 0 ∧ _).2
  induction Φ using MvPolynomial.induction_on with
  | C a => simpa using P.const_mem a
  | add p q hp hq => simpa only [map_add, add_sub_add_comm] using ⟨add_mem hp.1 hq.1, add_mem hp.2 hq.2⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [show ∀ f g : F, f * x i - g * y i = (f - g) * x i + g * (x i - y i) from fun _ _ => by ring]
    exact ⟨mem_of_le (Place.mul_mem hp.1 (h i).right) (by omega), add_mem
      (mem_of_le (Place.mul_mem hp.2 (h i).left) (by omega)) (mem_of_le (Place.mul_mem hp.1 (h i).diff) (by omega))⟩

/-- A polynomial of degree `d` multiplies the order of a pole by at most `d`. -/
theorem aeval_mem_of_totalDegree_le [Fintype σ] {b : ℤ} {x : σ → F} (hb : 0 ≤ b) (h : ∀ i, x i ∈ P.atLeast (-b))
    {Φ : MvPolynomial σ K} {d : ℕ} (hd : Φ.totalDegree ≤ d) : MvPolynomial.aeval x Φ ∈ P.atLeast (-(d * b)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Submodule.sum_mem _ fun s hs =>
    mem_of_le (Place.mul_mem (P.const_mem _) (Place.prod_mem fun i _ => Place.pow_mem (h i) (s i))) ?_
  have : ∑ i, (s i : ℤ) ≤ d := by exact_mod_cast (MvPolynomial.sum_le_totalDegree hs).trans hd
  rw [← sum_mul]
  linarith [mul_le_mul_of_nonneg_right this hb]

open Polynomial in
/-- If `t` vanishes at `P`, the order of a polynomial in `t` is that of its lowest term. -/
theorem aeval_mem_iff_dvd {t : F} (ht : 0 < P.ord t) (p : K[X]) (M : ℕ) :
    aeval t p ∈ P.atLeast (M * P.ord t) ↔ X ^ M ∣ p := by
  have value (q : K[X]) : P.HasValue (aeval t q) (q.coeff 0) := by
    rw [coeff_zero_eq_eval_zero, aeval_eq_sum_range, eval_eq_sum_range]
    exact .sum fun i _ => ((hasValue_zero_iff.2 (P.mem_of_le_ord ht)).pow i).smul _
  refine ⟨fun h => ?_, ?_⟩
  · induction M with
    | zero => simp
    | succ M ih =>
      obtain ⟨q, rfl⟩ := ih (mem_of_le h (by push_cast; linarith))
      have := Place.mul_mem (P.mem_of_le_ord (f := (t ^ M)⁻¹) le_rfl) h
      rw [map_mul, map_pow, aeval_X, inv_mul_cancel_left₀ (pow_ne_zero _ (P.ne_zero_of_ord_ne_zero ht.ne')), ord_inv,
        ord_pow] at this
      rw [pow_succ]
      exact mul_dvd_mul_left _ <| X_dvd_iff.2 <| (value q).unique <|
        hasValue_zero_iff.2 (mem_of_le this (by push_cast; linarith))
  · rintro ⟨q, rfl⟩
    simpa using Place.mul_mem (Place.pow_mem (P.mem_of_le_ord (f := t) le_rfl) M) (value q).regular

/-- A function vanishes at a place to an order no higher than its degree. -/
theorem ord_add_le_deg [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F] {G : Divisor K F} {f : F}
    (hf : f ∈ riemannRoch G) (f0 : f ≠ 0) (P : Place K F) : P.ord f + G P ≤ deg G := by
  simpa [deg_principal] using
    le_deg (G := principal K f + G) (fun P => neg_le_iff_add_nonneg.1 (le_ord (mem_riemannRoch.1 hf P) f0)) P

/-! ## The test -/

namespace Level

variable (X : Level K ℓ r)

theorem x_ne_zero (hℓ : 2 ≤ ℓ) {i : ℕ} (hi : i ≤ r) : X.x i ≠ 0 :=
  X.infinity.ne_zero_of_ord_ne_zero (by simp [X.ord_infinity i hi, show ℓ ≠ 0 by omega])

theorem coords_mem_origin (hℓ : 2 ≤ ℓ) (i : Fin (r + 1)) : X.coords i ∈ (X.placeAt 0).atLeast 1 :=
  hasValue_zero_iff.1 (X.hasValue_placeAt (fun _ => by simp [Follows, show ℓ ≠ 0 by omega]) i)

/-- At the origin, `n` rounds give every coordinate to order `n`. -/
theorem near_series (hℓ : 2 ≤ ℓ) (n : ℕ) (i : Fin (r + 1)) :
    Near (X.placeAt 0) n (X.coords i) (series ℓ n (X.coords 0) i) := by
  induction i using Fin.induction with
  | zero => exact ⟨X.coords_mem_origin hℓ 0, X.coords_mem_origin hℓ 0, by simp [series]⟩
  | succ i ih =>
    rw [series, Fin.val_succ, Function.iterate_succ_apply']
    exact ih.follower hℓ (X.follows i i.2) (X.coords_mem_origin hℓ _)

/-- A polynomial in the coordinates that vanishes to high order is zero. -/
theorem aeval_eq_zero_of_mem {Φ : MvPolynomial (Fin (r + 1)) K} {d M : ℕ} (hd : Φ.totalDegree ≤ d)
    (hM : d * ((r + 1) * ℓ ^ r) < M) {P : Place K X.F} (h : MvPolynomial.aeval X.coords Φ ∈ P.atLeast M) :
    MvPolynomial.aeval X.coords Φ = 0 := by
  have mem : MvPolynomial.aeval X.coords Φ ∈ riemannRoch ((d : ℤ) • ∑ i, poles K (X.coords i)) := by
    refine mem_riemannRoch.2 fun P => ?_
    have nonneg (i) (_ : i ∈ univ) : 0 ≤ poles K (X.coords i) P := by simp
    rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
    exact aeval_mem_of_totalDegree_le (sum_nonneg nonneg)
      (fun i => P.mem_of_le_ord (neg_le.1 (le_trans (by simp) (single_le_sum nonneg (mem_univ i))))) hd
  by_contra ne
  have high := le_ord h ne
  have low := ord_add_le_deg mem ne P
  have nonneg : 0 ≤ d * ∑ i, poles K (X.coords i) P := mul_nonneg d.cast_nonneg (sum_nonneg (by simp))
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, map_zsmul, smul_eq_mul, map_sum,
    show ∑ i, deg (poles K (X.coords i)) = (r + 1) * ℓ ^ r by simp [coords, X.deg_poles _ (Fin.is_le _)]] at low
  have : (d : ℤ) * ((r + 1) * ℓ ^ r) < M := mod_cast hM
  omega

/-- **A polynomial in the coordinates is zero if and only if the first `M` terms of its series are.** -/
theorem aeval_eq_zero_iff (hℓ : 2 ≤ ℓ) {Φ : MvPolynomial (Fin (r + 1)) K} {d M : ℕ} (hd : Φ.totalDegree ≤ d)
    (hM : d * ((r + 1) * ℓ ^ r) < M) : MvPolynomial.aeval X.coords Φ = 0 ↔
      .X ^ M ∣ MvPolynomial.aeval (fun i : Fin (r + 1) => series ℓ (M * ℓ ^ r) (.X : Polynomial K) i) Φ := by
  -- the order of `x₀` at the origin is between `1` and `ℓ ^ r`
  have t0 : X.coords 0 ≠ 0 := X.x_ne_zero hℓ r.zero_le
  have pos : 1 ≤ (X.placeAt 0).ord (X.coords 0) := le_ord (X.coords_mem_origin hℓ 0) t0
  have le : (X.placeAt 0).ord (X.coords 0) ≤ ℓ ^ r := by
    have := (ord_add_le_deg (G := poles K (X.coords 0)) (mem_riemannRoch.2 fun P => P.mem_of_le_ord (neg_le.1 (by simp)))
      t0 (X.placeAt 0)).trans_eq (X.deg_poles 0 r.zero_le)
    rw [poles_apply] at this
    omega
  -- so the function and its series agree modulo `x₀ ^ M`
  have near := mem_of_le (aeval_sub_aeval_mem (X.near_series hℓ (M * ℓ ^ r)) Φ)
    (m := M * (X.placeAt 0).ord (X.coords 0)) (by push_cast; gcongr)
  rw [← aeval_mem_iff_dvd pos, MvPolynomial.comp_aeval_apply]
  simp only [map_series, Polynomial.aeval_X]
  refine ⟨fun h => by simpa [h] using near, fun h => X.aeval_eq_zero_of_mem hd hM (P := X.placeAt 0) ?_⟩
  exact mem_of_le (by simpa using add_mem near h) (le_mul_of_one_le_right M.cast_nonneg pos)

end Level

end PermutedCodes.Tower
