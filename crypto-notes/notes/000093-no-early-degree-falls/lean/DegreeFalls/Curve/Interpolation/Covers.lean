import DegreeFalls.Curve.Interpolation.Degrees
import Shared.Algebra.MvPolynomial.Determinant

/-!
# Rational maps from the curve to a line

Three constructions turn statements about points of the curve into polynomials in the values of its maps, with control
of the degrees.

* The image of the curve under two maps has an equation (`Cover.exists_equation`).
* So has the relation "one step away" (`Cover.exists_step_equation`). Both equations are resultants.
* A polynomial on the curve descends along a map of degree `k` to one of a `k`-th of its degree
  (`Cover.exists_descent`). This is the reason why budgets are measured by the number of zeros on the curve.
-/

namespace DegreeFalls.Curve
open Finset

variable {K : Type} [Field K]

/-! ## Resultants -/

section
open Polynomial Lagrange
variable {S S' : Set K} {Z Z' : K → Finset K} {k d k' d' : ℕ}

/-- The Sylvester matrix has `m` columns of coefficients of `g` and `n` columns of coefficients of `f`. -/
theorem degreeLE_resultant {f g : K → K[X]} (hf : ∀ i, DegreeLE d fun a => (f a).coeff i)
    (hg : ∀ i, DegreeLE d' fun a => (g a).coeff i) (m n : ℕ) :
    DegreeLE (m * d' + n * d) fun a => resultant (f a) (g a) m n := by
  refine .mono (.det (d := Fin.addCases (fun _ => d') fun _ => d) fun i j => ?_) (by simp [Fin.sum_univ_add])
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs
  exacts [hg _, .const 0, hf _, .const 0]

theorem resultant_nodal (A B : Finset K) : resultant (nodal A id) (nodal B id) #A #B = ∏ a ∈ A, ∏ b ∈ B, (a - b) := by
  have := resultant_prod_left A (X - C ·) (nodal B id) #B (by simp) natDegree_nodal.le
  rw [nodal_eq A]
  simpa [eval_nodal] using this

/-- For `a ∈ S`, the set `Z a` consists of the `k` zeros of a polynomial that has degree at most `d` in `a`. -/
def IsFamily (S : Set K) (Z : K → Finset K) (k d : ℕ) : Prop :=
  ∃ A : K → K → K, (∀ x, DegreeLE d (A · x)) ∧ ∀ a ∈ S, #(Z a) = k ∧ ∃ c ≠ 0, ∀ x, A a x = c * ∏ r ∈ Z a, (x - r)

variable [Infinite K]

/-- By Lagrange's formula, the coefficients of that polynomial have degree at most `d` in `a` as well. -/
theorem IsFamily.exists_polynomial (h : IsFamily S Z k d) :
    ∃ p : K → K[X], (∀ i, DegreeLE d fun a => (p a).coeff i) ∧
      ∀ a ∈ S, #(Z a) = k ∧ ∃ c ≠ 0, p a = C c * nodal (Z a) id := by
  classical
  obtain ⟨A, deg, zeros⟩ := h
  obtain ⟨B, nodes⟩ := Infinite.exists_subset_card_eq K (k + 1)
  refine ⟨fun a => interpolate B id (A a), fun i => ?_, fun a ha => ?_⟩
  · simp only [interpolate_apply, finsetSum_coeff, coeff_C_mul]
    exact .sum fun b _ => (deg b).mul_const _
  · obtain ⟨card, c, hc, eq⟩ := zeros a ha
    refine ⟨card, c, hc, (eq_interpolate_of_eval_eq _ (Set.injOn_id _) ?_ (by simp [eq, eval_nodal])).symm⟩
    rw [degree_C_mul hc, degree_nodal, card, nodes]
    exact_mod_cast k.lt_succ_self

/-- The resultant of two families is a polynomial in both parameters, and vanishes where they have a common zero. -/
theorem IsFamily.exists_resultant (h : IsFamily S Z k d) (h' : IsFamily S' Z' k' d') :
    ∃ W, BidegreeLE (k' * d) (k * d') W ∧ ∀ a ∈ S, ∀ b ∈ S', (W a b = 0 ↔ ∃ x ∈ Z a, x ∈ Z' b) := by
  obtain ⟨p, deg, zeros⟩ := h.exists_polynomial
  obtain ⟨p', deg', zeros'⟩ := h'.exists_polynomial
  refine ⟨fun a b => resultant (p a) (p' b) k k', ⟨fun b => ?_, fun a => ?_⟩, fun a ha b hb => ?_⟩
  · exact (degreeLE_resultant (d' := 0) deg (fun _ => .const _) k k').mono (by simp)
  · exact (degreeLE_resultant (d := 0) (fun _ => .const _) deg' k k').mono (by simp)
  · obtain ⟨rfl, c, hc, eq⟩ := zeros a ha
    obtain ⟨rfl, c', hc', eq'⟩ := zeros' b hb
    dsimp only
    rw [eq, eq', resultant_C_mul_left, resultant_C_mul_right, resultant_nodal]
    simp [hc, hc', prod_eq_zero_iff, sub_eq_zero]

end

/-! ## Covers -/

/-- A rational function that takes each nonzero value at as many distinct points as its degree allows. Nothing is asked
of the value `0`, which Lean's division also gives to the poles. -/
structure Cover (K : Type) [Field K] where
  toFun : K → K
  degree : ℕ
  num : K → K
  den : K → K
  fibre : K → Finset K
  degree_pos : 0 < degree
  degree_num : DegreeLE degree num
  degree_den : DegreeLE degree den
  eq_div (u : K) : toFun u = num u / den u
  mem_fibre {t u : K} : t ≠ 0 → (u ∈ fibre t ↔ toFun u = t)
  card_fibre {t : K} : t ≠ 0 → #(fibre t) = degree

namespace Cover

instance : CoeFun (Cover K) fun _ => K → K := ⟨toFun⟩

variable (φ ψ : Cover K) {t u : K}

theorem den_ne_zero (h : φ u ≠ 0) : φ.den u ≠ 0 := fun zero => h (by rw [φ.eq_div, zero, div_zero])

theorem num_eq (h : φ u ≠ 0) : φ.num u = φ u * φ.den u := by rw [φ.eq_div, div_mul_cancel₀ _ (φ.den_ne_zero h)]

theorem exists_eq (ht : t ≠ 0) : ∃ u, φ u = t :=
  (card_pos.1 (φ.degree_pos.trans_eq (φ.card_fibre ht).symm)).imp fun _ => (φ.mem_fibre ht).1

variable [Infinite K]

/-- The equation of a fibre. -/
theorem exists_factorization (ht : t ≠ 0) : ∃ c ≠ 0, ∀ x, φ.num x - t * φ.den x = c * ∏ u ∈ φ.fibre t, (x - u) := by
  classical
  have deg : DegreeLE φ.degree fun x => φ.num x - t * φ.den x := φ.degree_num.sub (φ.degree_den.const_mul t)
  refine deg.exists_eq_mul_prod (φ.card_fibre ht).ge (fun u hu => ?_) ?_
  · obtain rfl := (φ.mem_fibre ht).1 hu
    exact sub_eq_zero.2 (φ.num_eq ht)
  · obtain ⟨t', other⟩ := Infinite.exists_notMem_finset {0, t}
    obtain ⟨nonzero, ne⟩ : t' ≠ 0 ∧ t' ≠ t := by simpa using other
    obtain ⟨u, rfl⟩ := φ.exists_eq nonzero
    exact ⟨u, by rw [φ.num_eq nonzero, ← sub_mul]; exact mul_ne_zero (sub_ne_zero.2 ne) (φ.den_ne_zero nonzero)⟩

theorem isFamily_fibre : IsFamily {0}ᶜ φ.fibre φ.degree 1 :=
  ⟨fun t x => φ.num x - t * φ.den x, fun _ => .sub (.const _) (degreeLE_id.mul_const _),
    fun _ ht => ⟨φ.card_fibre ht, φ.exists_factorization ht⟩⟩

/-- The points one step away from `u`, that is, the other points of its fibre. -/
theorem isFamily_steps [DecidableEq K] :
    IsFamily {u | φ u ≠ 0} (fun u => (φ.fibre (φ u)).erase u) (φ.degree - 1) (φ.degree - 1) := by
  obtain ⟨p, hp, num⟩ := φ.degree_num.exists_slope
  obtain ⟨q, hq, den⟩ := φ.degree_den.exists_slope
  refine ⟨fun u x => p u x * φ.den u - q u x * φ.num u, fun x => ?_, fun u (hu : φ u ≠ 0) => ?_⟩
  · exact (((hp.1 x).mul_const (φ.den x)).sub ((hq.1 x).mul_const (φ.num x))).congr fun u => by
      linear_combination p u x * den u x - q u x * num u x
  have card : #((φ.fibre (φ u)).erase u) = φ.degree - 1 := by
    rw [card_erase_of_mem ((φ.mem_fibre hu).2 rfl), φ.card_fibre hu]
  obtain ⟨c, hc, fibre⟩ := φ.exists_factorization hu
  have zeros (x) : (p u x * φ.den u - q u x * φ.num u) * (x - u) = 0 ↔ x ∈ φ.fibre (φ u) := by
    have : (p u x * φ.den u - q u x * φ.num u) * (x - u) = φ.den u * (φ.num x - φ u * φ.den x) := by
      linear_combination φ.num u * den u x - φ.den u * num u x - φ.den x * φ.num_eq hu
    rw [this, fibre]
    simp [φ.den_ne_zero hu, hc, prod_eq_zero_iff, sub_eq_zero]
  refine ⟨card,
    DegreeLE.exists_eq_mul_prod (((hp.2 u).mul_const _).sub ((hq.2 u).mul_const _)) card.ge (fun x hx => ?_) ?_⟩
  · exact (mul_eq_zero.1 ((zeros x).2 (mem_of_mem_erase hx))).resolve_right (sub_ne_zero.2 (ne_of_mem_erase hx))
  · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (φ.fibre (φ u))
    exact ⟨x, left_ne_zero_of_mul (mt (zeros x).1 hx)⟩

/-- The equation of the image of the curve under two maps. -/
theorem exists_equation :
    ∃ W, BidegreeLE ψ.degree φ.degree W ∧ ∀ s ≠ 0, ∀ t ≠ 0, (W s t = 0 ↔ ∃ u, φ u = s ∧ ψ u = t) := by
  obtain ⟨W, deg, zeros⟩ := φ.isFamily_fibre.exists_resultant ψ.isFamily_fibre
  exact ⟨W, by simpa using deg, fun s hs t ht => by simp only [zeros s hs t ht, φ.mem_fibre hs, ψ.mem_fibre ht]⟩

/-- The equation which says that `φ` has the value `s` at a point that is one step of `ψ` away from `u`. -/
theorem exists_step_equation : ∃ W, BidegreeLE (ψ.degree - 1) (φ.degree * (ψ.degree - 1)) W ∧
    ∀ s ≠ 0, ∀ u, ψ u ≠ 0 → (W s u = 0 ↔ ∃ u', φ u' = s ∧ u' ≠ u ∧ ψ u' = ψ u) := by
  classical
  obtain ⟨W, deg, zeros⟩ := φ.isFamily_fibre.exists_resultant ψ.isFamily_steps
  exact ⟨W, by simpa using deg, fun s hs u hu => by
    simp only [zeros s hs u hu, mem_erase, φ.mem_fibre hs, ψ.mem_fibre hu]⟩

/-! ## Descent -/

/-- A polynomial on the curve can be written to the base `φ`, with digits of degree less than that of `φ`. -/
theorem exists_expansion {d : ℕ} {H : K → K} (hH : DegreeLE (φ.degree * d + (φ.degree - 1)) H) :
    ∃ c, BidegreeLE d (φ.degree - 1) c ∧ ∀ u, φ u ≠ 0 → H u = φ.den u ^ d * c (φ u) u := by
  induction d generalizing H with
  | zero => exact ⟨fun _ => H, ⟨fun _ => .const _, fun _ => by simpa using hH⟩, by simp⟩
  | succ d ih =>
    -- The first digit is read off on the fibre over `1`, and the rest is divisible by the equation of this fibre.
    obtain ⟨digit, deg, agrees⟩ := exists_interpolant (φ.fibre 1) fun u => H u / φ.den u ^ (d + 1)
    rw [φ.card_fibre one_ne_zero] at deg
    have difference := hH.sub (((φ.degree_den.pow (d + 1)).mono (mul_comm _ _).le).mul deg)
    obtain ⟨rest, deg_rest, eq⟩ := DegreeLE.exists_quotient difference (A := φ.fibre 1) fun u hu => by
      have : φ.den u ≠ 0 := φ.den_ne_zero (ne_of_eq_of_ne ((φ.mem_fibre one_ne_zero).1 hu) one_ne_zero)
      rw [agrees u hu, mul_div_cancel₀ _ (pow_ne_zero _ this), sub_self]
    obtain ⟨a, ha, fibre⟩ := φ.exists_factorization (one_ne_zero (α := K))
    obtain ⟨c, hc, expansion⟩ := ih (H := fun u => a⁻¹ * rest u) <| (deg_rest.const_mul _).mono <| by
      rw [φ.card_fibre one_ne_zero, mul_add_one]
      omega
    refine ⟨fun t u => digit u + c t u * (t - 1),
      ⟨fun u => .add (.const _) ((hc.1 u).mul (degreeLE_id.sub (.const 1))),
        fun t => deg.add ((hc.2 t).mul_const _)⟩, fun u hu => ?_⟩
    have rest_eq := (inv_mul_eq_iff_eq_mul₀ ha).1 (expansion u hu)
    linear_combination eq u + (∏ r ∈ φ.fibre 1, (u - r)) * rest_eq + φ.den u ^ d * c (φ u) u * (φ.num_eq hu - fibre u)

/-- **Descent along a map of degree `k`.** A linear rule turns each polynomial `H` on the curve, of degree less than
`k (d + 1)`, into a polynomial of degree at most `d` on the line. The new polynomial keeps the value of `H` at one
chosen point `u₀`, and vanishes beneath each fibre on which `H` vanishes. The rule is to evaluate the digits of `H` at
`u₀`. -/
theorem exists_descent (d : ℕ) {u₀ : K} (h₀ : φ u₀ ≠ 0) :
    ∃ (B : Finset K) (g : K → K → K), (∀ b ∈ B, DegreeLE d (g b)) ∧ ∀ H, DegreeLE (φ.degree * d + (φ.degree - 1)) H →
      ∑ b ∈ B, H b * g b (φ u₀) = H u₀ ∧ ∀ t ≠ 0, (∀ u, φ u = t → H u = 0) → ∑ b ∈ B, H b * g b t = 0 := by
  obtain ⟨B, ℓ, -, hℓ, nodes⟩ := exists_nodes (Set.infinite_univ (α := K)) (φ.degree * d + (φ.degree - 1))
  choose! c deg expansion using fun b hb => φ.exists_expansion (hℓ b hb)
  refine ⟨B, fun b t => φ.den u₀ ^ d * c b t u₀, fun b hb => ((deg b hb).1 u₀).const_mul _, fun H hH => ?_⟩
  have digits (u) (hu : φ u ≠ 0) : H u = φ.den u ^ d * ∑ b ∈ B, H b * c b (φ u) u := by
    rw [nodes H hH u, mul_sum]
    exact sum_congr rfl fun b hb => by rw [expansion b hb u hu, mul_left_comm]
  simp only [mul_left_comm (H _), ← mul_sum]
  refine ⟨(digits u₀ h₀).symm, fun t ht zero => mul_eq_zero_of_right _ ?_⟩
  refine DegreeLE.eq_zero (.sum fun b hb => ((deg b hb).2 t).const_mul (H b)) (A := φ.fibre t)
    ((Nat.sub_lt φ.degree_pos one_pos).trans_eq (φ.card_fibre ht).symm) (fun u hu => ?_) u₀
  obtain rfl := (φ.mem_fibre ht).1 hu
  exact (mul_eq_zero.1 (digits u ht ▸ zero u rfl)).resolve_left (pow_ne_zero _ (φ.den_ne_zero ht))

end Cover
end DegreeFalls.Curve
