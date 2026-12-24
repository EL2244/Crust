import PermutedCodes.Tower.Constants
import Shared.Algebra.Polynomial.Lagrange

/-!
# The two sides of the equation of the tower

The equation is `lhs y = rhs x`. The left side is additive and multiplies the order of a pole by `ℓ`. The right side is
`1 / lhs (1 / x)`, and at a pole of `x` it has the same principal part as `x`.
-/

noncomputable section

namespace PermutedCodes.Tower

open Finset Place

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] {ℓ : ℕ} {x y c : F} {P : Place K F}

/-- The left side of the equation. -/
def lhs (ℓ : ℕ) (y : F) : F := y ^ ℓ + y

/-- The right side of the equation. -/
def rhs (ℓ : ℕ) (x : F) : F := x ^ ℓ / (x ^ (ℓ - 1) + 1)

/-! ## Identities -/

theorem map_lhs (φ : F →+* F') (y : F) : φ (lhs ℓ y) = lhs ℓ (φ y) := by simp [lhs]

theorem lhs_mul (hc : c ^ ℓ = c) (y : F) : lhs ℓ (c * y) = c * lhs ℓ y := by rw [lhs, lhs, mul_pow, hc, mul_add]

theorem lhs_add [Fintype K] (hK : IsSquareField K ℓ) (x y : F) : lhs ℓ (x + y) = lhs ℓ x + lhs ℓ y := by
  rw [lhs, hK.add_pow, add_add_add_comm, lhs, lhs]

theorem lhs_sub [Fintype K] (hK : IsSquareField K ℓ) (x y : F) : lhs ℓ (x - y) = lhs ℓ x - lhs ℓ y :=
  eq_sub_of_add_eq (by rw [← lhs_add hK, sub_add_cancel])

theorem lhs_eq_mul (two : 2 ≤ ℓ) (x : F) : lhs ℓ x = (x ^ (ℓ - 1) + 1) * x := by
  rw [add_mul, one_mul, ← pow_succ, Nat.sub_add_cancel (by omega), lhs]

theorem rhs_eq_div (two : 2 ≤ ℓ) (x : F) : rhs ℓ x = x ^ ℓ * x / lhs ℓ x := by
  by_cases x0 : x = 0
  · simp [rhs, x0, show ℓ ≠ 0 by omega]
  rw [lhs_eq_mul two, mul_div_mul_right _ _ x0, rhs]

theorem rhs_eq_inv (two : 2 ≤ ℓ) (x : F) : rhs ℓ x = (lhs ℓ x⁻¹)⁻¹ := by
  by_cases x0 : x = 0
  · simp [rhs, lhs, x0, show ℓ ≠ 0 by omega]
  rw [rhs_eq_div two, lhs, lhs, inv_pow, inv_add_inv (pow_ne_zero _ x0) x0, inv_div]

theorem rhs_div (two : 2 ≤ ℓ) (hc : c ^ ℓ = c) (y : F) : rhs ℓ (c / y) = c / lhs ℓ y := by
  rw [rhs_eq_inv two, inv_div, div_eq_inv_mul, lhs_mul (by rw [inv_pow, hc]), ← div_eq_inv_mul, inv_div]

/-- The symmetry of the equation: `x ↦ c / x` turns a solution into one that runs backwards. -/
theorem mirror (two : 2 ≤ ℓ) (hc : c ^ ℓ = c) (h : lhs ℓ y = rhs ℓ x) : lhs ℓ (c / x) = rhs ℓ (c / y) := by
  rw [rhs_div two hc, h, rhs_eq_inv two, div_eq_mul_inv, lhs_mul hc, div_eq_mul_inv, inv_inv]

theorem Follows.denominator_ne_zero (two : 2 ≤ ℓ) (h : Follows ℓ x y) : x ^ (ℓ - 1) + 1 ≠ 0 := fun zero => by
  rw [Follows, zero, mul_zero] at h
  simp [eq_zero_of_pow_eq_zero h.symm, show ℓ - 1 ≠ 0 by omega] at zero

theorem Follows.lhs_eq_rhs (two : 2 ≤ ℓ) (h : Follows ℓ x y) : lhs ℓ y = rhs ℓ x :=
  (eq_div_iff (h.denominator_ne_zero two)).2 h

/-! ## The left side at a place -/

theorem lhs_regular (hy : y ∈ P.atLeast 0) : lhs ℓ y ∈ P.atLeast 0 :=
  Submodule.add_mem _ (mem_of_le (Place.pow_mem hy ℓ) (by simp)) hy

/-- The left side multiplies the order of a pole by `ℓ`, and makes no new poles. -/
theorem min_ord_lhs (two : 2 ≤ ℓ) (P : Place K F) (y : F) : min 0 (P.ord (lhs ℓ y)) = ℓ * min 0 (P.ord y) := by
  rcases le_or_gt 0 (P.ord y) with regular | pole
  · have := (P.mem_atLeast_of_nonpos le_rfl).1 (lhs_regular (ℓ := ℓ) (P.mem_of_le_ord regular))
    rw [min_eq_left regular, min_eq_left this, mul_zero]
  have lt : ℓ * P.ord y < P.ord y := by nlinarith [show (2 : ℤ) ≤ ℓ by omega]
  have := ord_add_of_mem (pow_ne_zero ℓ (P.ne_zero_of_ord_ne_zero pole.ne))
    (P.mem_of_le_ord (f := y) (by rw [ord_pow]; omega))
  rw [lhs, this.2, ord_pow, min_eq_right pole.le, min_eq_right (by omega)]

theorem ord_lhs_neg_iff (two : 2 ≤ ℓ) : P.ord (lhs ℓ y) < 0 ↔ P.ord y < 0 := by
  have : min 0 (P.ord (lhs ℓ y)) = 0 ↔ min 0 (P.ord y) = 0 := by
    rw [min_ord_lhs two, mul_eq_zero, or_iff_right (by omega)]
  omega

theorem ord_lhs_of_pole (two : 2 ≤ ℓ) (pole : P.ord y < 0) : P.ord (lhs ℓ y) = ℓ * P.ord y := by
  simpa only [min_eq_right pole.le, min_eq_right ((ord_lhs_neg_iff two).2 pole).le] using min_ord_lhs two P y

open Polynomial in
/-- The left side is the product of the `y - α` over its zeros `α` in `K`. -/
theorem lhs_eq_prod [Fintype K] [DecidableEq K] (hK : IsSquareField K ℓ) (y : F) :
    lhs ℓ y = ∏ α : K with α ^ ℓ + α = 0, (y - algebraMap K F α) := by
  have two := hK.two_le
  have degree : (X ^ ℓ + X : K[X]).natDegree = ℓ := by rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp; omega
  have factors : (X ^ ℓ + X : K[X]) = Lagrange.nodal {α : K | α ^ ℓ + α = 0} id :=
    eq_of_monic_of_dvd_of_natDegree_le Lagrange.nodal_monic (monic_X_pow_add (by rw [degree_X]; exact_mod_cast two))
      (Lagrange.nodal_dvd (Set.injOn_id _) (by simp)) (by rw [degree, Lagrange.natDegree_nodal, hK.card_kernel])
  simpa [Lagrange.nodal, lhs] using congrArg (aeval y) factors

/-- Where `lhs y` vanishes, `y` has a value in the subfield with `ℓ` elements. -/
theorem exists_value_of_lhs [Fintype K] (hK : IsSquareField K ℓ) (h : lhs ℓ y ∈ P.atLeast 1) :
    ∃ α : K, lhs ℓ α = 0 ∧ P.HasValue y α := by
  classical
  by_contra none
  rw [lhs_eq_prod hK] at h
  refine prod_induction _ (· ∉ P.atLeast 1) (fun f g hf hg => ?_) (by simp [mem_atLeast])
    (fun α hα value => none ⟨α, (mem_filter.1 hα).2, value⟩) h
  rw [mem_atLeast, Classical.not_imp] at hf hg ⊢
  exact ⟨mul_ne_zero hf.1 hg.1, by rw [P.ord_mul hf.1 hg.1]; omega⟩

/-! ## The right side at a place -/

/-- At a pole of `x`, the right side has the same principal part as `x`. -/
theorem rhs_sub_regular (two : 2 ≤ ℓ) (pole : P.ord x < 0) : rhs ℓ x - x ∈ P.atLeast 0 := by
  have x0 := P.ne_zero_of_ord_ne_zero pole.ne
  have l0 := P.ne_zero_of_ord_ne_zero ((ord_lhs_neg_iff two).2 pole).ne
  have eq : rhs ℓ x - x = -(x ^ 2 / lhs ℓ x) := by rw [rhs_eq_div two]; field_simp; rw [lhs]; ring
  refine P.mem_of_le_ord ?_
  rw [eq, ord_neg, P.ord_div (pow_ne_zero _ x0) l0, ord_pow, ord_lhs_of_pole two pole]
  push_cast
  nlinarith [show (2 : ℤ) ≤ ℓ by omega]

theorem ord_rhs_of_pole (two : 2 ≤ ℓ) (pole : P.ord x < 0) : P.ord (rhs ℓ x) = P.ord x := by
  simpa using (ord_add_of_mem (P.ne_zero_of_ord_ne_zero pole.ne) (mem_of_le (rhs_sub_regular two pole) (by omega))).2

/-- Where `lhs x` has no zero or pole, neither has `rhs x`. -/
theorem ord_rhs_eq_zero (two : 2 ≤ ℓ) (h : P.ord (lhs ℓ x) = 0) : P.ord (rhs ℓ x) = 0 := by
  by_cases l0 : lhs ℓ x = 0
  · simp [rhs_eq_div two, l0]
  have regular : 0 ≤ P.ord x := not_lt.1 fun pole => ((ord_lhs_neg_iff two).2 pole).ne h
  rw [lhs_eq_mul two] at h l0
  obtain ⟨d0, x0⟩ := mul_ne_zero_iff.1 l0
  have := P.mem_ring.1 (add_mem (_root_.pow_mem (P.mem_ring.2 regular) (ℓ - 1)) P.ring.one_mem)
  rw [P.ord_mul d0 x0] at h
  rw [rhs, P.ord_div (pow_ne_zero _ x0) d0, ord_pow, show P.ord x = 0 by omega]
  omega

/-- The right side has the expected value at a solution of the equation in `K`. -/
theorem hasValue_rhs (two : 2 ≤ ℓ) {a b : K} (hx : P.HasValue x a) (h : Follows ℓ a b) : P.HasValue (rhs ℓ x) (lhs ℓ b) := by
  have denominator : P.HasValue (x ^ (ℓ - 1) + 1) (a ^ (ℓ - 1) + 1) := by
    simpa using (hx.pow (ℓ - 1)).add (P.hasValue_const 1)
  obtain ⟨d0, unit⟩ := ord_add_of_mem (P := P) ((map_ne_zero (algebraMap K F)).2 (h.denominator_ne_zero two))
    (by rw [P.ord_const]; exact denominator)
  rw [add_sub_cancel] at d0 unit
  have numerator := (hx.pow ℓ).sub ((P.hasValue_const (lhs ℓ b)).mul denominator)
  rw [show lhs ℓ b * _ = _ from h, sub_self, hasValue_zero_iff] at numerator
  have := Place.mul_mem numerator
    (P.mem_of_le_ord (f := (x ^ (ℓ - 1) + 1)⁻¹) (n := 0) (by simp [unit, P.ord_const, -map_add]))
  rwa [sub_mul, mul_inv_cancel_right₀ d0, ← div_eq_mul_inv] at this

/-! ## Both sides have degree `ℓ` -/

variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]

theorem deg_poles_lhs (two : 2 ≤ ℓ) (y : F) : deg (poles K (lhs ℓ y)) = ℓ * deg (poles K y) := by
  have neg (n : ℤ) : max 0 (-n) = -min 0 n := by omega
  rw [← smul_eq_mul, ← map_zsmul deg]
  congr 1
  ext P
  simp only [poles_apply, Finsupp.smul_apply, smul_eq_mul, neg, min_ord_lhs two, mul_neg]

theorem deg_poles_rhs (two : 2 ≤ ℓ) (x : F) : deg (poles K (rhs ℓ x)) = ℓ * deg (poles K x) := by
  have inv (f : F) : deg (poles K f⁻¹) = deg (poles K f) := by
    have zeros : poles K f⁻¹ = principal K f + poles K f := Finsupp.ext fun P => by simp; omega
    rw [zeros, map_add, deg_principal, zero_add]
  rw [rhs_eq_inv two, inv, deg_poles_lhs two, inv]

end PermutedCodes.Tower
