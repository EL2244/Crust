import Shared.Algebra.MvPolynomial.Lines
import Shared.Algebra.MvPolynomial.Nullstellensatz
import Shared.Algebra.Polynomial.Lagrange

/-!
# Polynomials of bounded degree in each variable

Over an infinite field a polynomial is determined by its values, so the interpolation problem is treated with functions.
A function has the degrees `e` if, along each line parallel to the axis of `v`, it is a polynomial of degree at most
`e v`. By Lagrange's formula these are exactly the polynomials with these degrees.
-/

namespace DegreeFalls.Curve
open Finset Function Polynomial

variable {K V ι : Type} [Field K]

/-! ## One variable -/

/-- The function is a polynomial of degree at most `d`. -/
abbrev DegreeLE (d : ℕ) (f : K → K) : Prop := HasDegreeLEIn (fun a (_ : Unit) => a) f d

/-- The function is a polynomial of degree at most `d` in its first argument and at most `d'` in its second. -/
def BidegreeLE (d d' : ℕ) (W : K → K → K) : Prop := (∀ b, DegreeLE d (W · b)) ∧ ∀ a, DegreeLE d' (W a)

theorem degreeLE_id : DegreeLE 1 fun a : K => a := HasDegreeLEIn.coord (v := fun a (_ : Unit) => a) ()

theorem degreeLE_eval {d : ℕ} {q : K[X]} (deg : q.natDegree ≤ d) : DegreeLE d (q.eval ·) :=
  (degreeLE_id.polynomial_eval deg).mono (mul_one d).le

theorem degreeLE_prod_sub (A : Finset K) : DegreeLE #A fun x => ∏ a ∈ A, (x - a) :=
  (HasDegreeLEIn.prod fun a _ => degreeLE_id.sub (.const a)).mono (by simp)

namespace DegreeLE
variable {d : ℕ} {f : K → K} {A : Finset K}

theorem pow_of_linear (h : DegreeLE 1 f) {n : ℕ} (le : n ≤ d) : DegreeLE d fun a => f a ^ n :=
  (h.pow n).mono (by omega)

theorem exists_polynomial (h : DegreeLE d f) : ∃ q : K[X], q.natDegree ≤ d ∧ f = (q.eval ·) := by
  obtain ⟨p, deg, eq⟩ := h
  exact ⟨MvPolynomial.aeval (fun _ => X) p, (p.aeval_natDegree_le deg _ fun _ => natDegree_X_le).trans_eq (mul_one d),
    _root_.funext fun a => by simp [eq, MvPolynomial.polynomial_eval_aeval]⟩

theorem eq_zero (h : DegreeLE d f) (many : d < #A) (zero : ∀ a ∈ A, f a = 0) (x : K) : f x = 0 := by
  obtain ⟨q, deg, rfl⟩ := h.exists_polynomial
  simp [eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q A zero (deg.trans_lt many)]

theorem exists_quotient (h : DegreeLE d f) (zero : ∀ a ∈ A, f a = 0) :
    ∃ g, DegreeLE (d - #A) g ∧ ∀ x, f x = (∏ a ∈ A, (x - a)) * g x := by
  obtain ⟨p, deg, rfl⟩ := h.exists_polynomial
  obtain ⟨q, rfl⟩ : Lagrange.nodal A id ∣ p := Lagrange.nodal_dvd (Set.injOn_id _) zero
  refine ⟨(q.eval ·), degreeLE_eval ?_, fun x => by simp [Lagrange.eval_nodal]⟩
  obtain rfl | hq := eq_or_ne q 0
  · simp
  · rw [natDegree_mul Lagrange.nodal_ne_zero hq, Lagrange.natDegree_nodal] at deg
    omega

/-- A nonzero polynomial with as many zeros as its degree allows is the product of the corresponding factors. -/
theorem exists_eq_mul_prod (h : DegreeLE d f) (many : d ≤ #A) (zero : ∀ a ∈ A, f a = 0) (nonzero : ∃ x, f x ≠ 0) :
    ∃ c ≠ 0, ∀ x, f x = c * ∏ a ∈ A, (x - a) := by
  obtain ⟨g, deg, hg⟩ := h.exists_quotient zero
  obtain ⟨c, constant⟩ := hasDegreeLEIn_zero_iff.1 (deg.mono (by omega))
  have eq (x) : f x = c * ∏ a ∈ A, (x - a) := by rw [hg, constant, mul_comm]
  obtain ⟨x, hx⟩ := nonzero
  exact ⟨c, left_ne_zero_of_mul (eq x ▸ hx), eq⟩

/-- The divided difference of a polynomial. -/
theorem exists_slope (h : DegreeLE d f) :
    ∃ g, BidegreeLE (d - 1) (d - 1) g ∧ ∀ u x, f x - f u = g u x * (x - u) := by
  obtain ⟨q, deg, rfl⟩ := h.exists_polynomial
  refine ⟨fun u x => ∑ i ∈ range (d + 1), q.coeff i * ∑ j ∈ range i, x ^ j * u ^ (i - 1 - j),
    ⟨fun x => ?_, fun u => ?_⟩, fun u x => ?_⟩
  · exact .sum fun i hi => .const_mul _ (.sum fun j _ => (degreeLE_id.pow_of_linear (by grind)).const_mul _)
  · exact .sum fun i hi => .const_mul _ (.sum fun j hj => (degreeLE_id.pow_of_linear (by grind)).mul_const _)
  · simp only [eval_eq_sum_range' (Nat.lt_succ_of_le deg)]
    rw [← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_assoc, geom_sum₂_mul, mul_sub]

end DegreeLE

theorem exists_interpolant (A : Finset K) (f : K → K) : ∃ g, DegreeLE (#A - 1) g ∧ ∀ a ∈ A, g a = f a := by
  classical
  exact ⟨_, degreeLE_eval (Lagrange.natDegree_interpolate_le f),
    fun _ => Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _)⟩

/-- A polynomial is a fixed linear function of its values at enough nodes, which can be taken from any infinite set. -/
theorem exists_nodes {S : Set K} (hS : S.Infinite) (d : ℕ) :
    ∃ (B : Finset K) (ℓ : K → K → K), ↑B ⊆ S ∧ (∀ b ∈ B, DegreeLE d (ℓ b)) ∧
      ∀ f, DegreeLE d f → ∀ x, f x = ∑ b ∈ B, f b * ℓ b x := by
  classical
  obtain ⟨B, sub, card⟩ := hS.exists_subset_card_eq (d + 1)
  refine ⟨B, fun b x => (Lagrange.basis B id b).eval x, sub, fun b hb => degreeLE_eval ?_, fun f hf x => ?_⟩
  · simp [Lagrange.natDegree_basis (Set.injOn_id _) hb, card]
  · obtain ⟨q, deg, rfl⟩ := hf.exists_polynomial
    simpa [Lagrange.eval_basis] using
      Lagrange.eval_eq_sum (s := B) (Set.injOn_id _) (mem_degreeLT.1 (card ▸ mem_degreeLT_succ.2 deg)) x

/-! ## Several variables -/

variable [DecidableEq V]

/-- The function is a polynomial of degree at most `e v` in each variable `v`. -/
def DegreesLE (e : V → ℕ) (F : (V → K) → K) : Prop := ∀ v η, DegreeLE (e v) fun a => F (update η v a)

/-- Solutions extend from the set `A`: a polynomial with the degrees `e` that vanishes on the part of `Z` within `A`
agrees on `A` with one that vanishes on all of `Z`. -/
def Extends (e : V → ℕ) (Z A : Set (V → K)) : Prop :=
  ∀ Ψ, DegreesLE e Ψ → (∀ η ∈ Z, η ∈ A → Ψ η = 0) → ∃ F, DegreesLE e F ∧ (∀ η ∈ Z, F η = 0) ∧ ∀ η ∈ A, F η = Ψ η

theorem DegreeLE.degreesLE {d : ℕ} {f : K → K} (h : DegreeLE d f) (v : V) :
    DegreesLE (fun w => if w = v then d else 0) fun η => f (η v) := by
  intro w η
  obtain rfl | ne := eq_or_ne w v
  · simpa using h
  · simpa only [update_of_ne ne.symm] using HasDegreeLEIn.const _

theorem BidegreeLE.degreesLE {d d' : ℕ} {W : K → K → K} (h : BidegreeLE d d' W) {v v' : V} (ne : v ≠ v') :
    DegreesLE (fun w => (if w = v then d else 0) + if w = v' then d' else 0) fun η => W (η v) (η v') := by
  intro w η
  obtain rfl | hv := eq_or_ne w v
  · simpa [ne, ne.symm] using h.1 (η v')
  obtain rfl | hv' := eq_or_ne w v'
  · simpa [ne, ne.symm] using h.2 (η v)
  · simpa only [update_of_ne hv.symm, update_of_ne hv'.symm] using HasDegreeLEIn.const _

namespace DegreesLE
variable {e e' : V → ℕ} {F G : (V → K) → K}

theorem mono (h : DegreesLE e F) (le : ∀ v, e v ≤ e' v) : DegreesLE e' F := fun v η => (h v η).mono (le v)

theorem const (c : K) : DegreesLE e fun _ => c := fun _ _ => .const c

theorem add (hF : DegreesLE e F) (hG : DegreesLE e G) : DegreesLE e fun η => F η + G η :=
  fun v η => (hF v η).add (hG v η)

theorem sub (hF : DegreesLE e F) (hG : DegreesLE e G) : DegreesLE e fun η => F η - G η :=
  fun v η => (hF v η).sub (hG v η)

theorem mul (hF : DegreesLE e F) (hG : DegreesLE e' G) : DegreesLE (fun v => e v + e' v) fun η => F η * G η :=
  fun v η => (hF v η).mul (hG v η)

theorem const_mul (h : DegreesLE e F) (c : K) : DegreesLE e fun η => c * F η := fun v η => (h v η).const_mul c

theorem sum {S : Finset ι} {F : ι → (V → K) → K} (h : ∀ i ∈ S, DegreesLE e (F i)) :
    DegreesLE e fun η => ∑ i ∈ S, F i η :=
  fun v η => .sum fun i hi => h i hi v η

theorem prod {S : Finset ι} {F : ι → (V → K) → K} {e : ι → V → ℕ} (h : ∀ i ∈ S, DegreesLE (e i) (F i)) :
    DegreesLE (fun v => ∑ i ∈ S, e i v) fun η => ∏ i ∈ S, F i η :=
  fun v η => .prod fun i hi => h i hi v η

/-- Substituting a constant for one variable. -/
theorem fix (h : DegreesLE e F) (v : V) (a : K) : DegreesLE (update e v 0) fun η => F (update η v a) := by
  intro w η
  obtain rfl | ne := eq_or_ne w v
  · simpa only [update_idem] using HasDegreeLEIn.const _
  · simpa only [update_comm ne, update_of_ne ne] using h w (update η v a)

/-- Substituting constants for the variables `R`. -/
theorem fix_all (h : DegreesLE e F) (R : Finset V) (ξ : V → K) :
    DegreesLE (fun v => if v ∈ R then 0 else e v) fun η => F (R.piecewise ξ η) := by
  intro v η
  by_cases hv : v ∈ R
  · refine (HasDegreeLEIn.const (F (R.piecewise ξ η))).congr fun a => congrArg F ?_
    exact R.piecewise_congr (fun _ _ => rfl) fun w hw => (update_of_ne (ne_of_mem_of_not_mem hv hw).symm a η).symm
  · simpa only [ite_eq_right hv, R.update_piecewise_of_notMem _ _ hv] using h v (R.piecewise ξ η)

/-- Division by linear factors in the variable `v`. It is exact on each line on which `F` has the zeros `A`. -/
theorem exists_quotient [Infinite K] (h : DegreesLE e F) (v : V) (A : Finset K) :
    ∃ G, DegreesLE (update e v (e v - #A)) G ∧
      (∀ η, (∀ a ∈ A, F (update η v a) = 0) → F η = (∏ a ∈ A, (η v - a)) * G η) ∧
      ∀ η, (∀ a, F (update η v a) = 0) → G η = 0 := by
  obtain ⟨B, ℓ, outside, deg, nodes⟩ := exists_nodes A.finite_toSet.infinite_compl (e v - #A)
  refine ⟨fun η => ∑ b ∈ B, (∏ a ∈ A, (b - a))⁻¹ * F (update η v b) * ℓ b (η v), sum fun b hb => ?_,
    fun η zero => ?_, fun η zero => by simp [zero]⟩
  · refine (((h.fix v b).const_mul _).mul ((deg b hb).degreesLE v)).mono fun w => ?_
    by_cases hw : w = v <;> simp [hw]
  · obtain ⟨g, hg, eq⟩ := (h v η).exists_quotient zero
    have value (b) (hb : b ∈ B) : (∏ a ∈ A, (b - a))⁻¹ * F (update η v b) = g b := by
      have : ∏ a ∈ A, (b - a) ≠ 0 := prod_ne_zero_iff.2 fun a ha => sub_ne_zero.2 fun e => outside hb (e ▸ ha)
      rw [eq b, inv_mul_cancel_left₀ this]
    have := eq (η v)
    rw [update_eq_self, nodes g hg] at this
    exact this.trans (congrArg _ (sum_congr rfl fun b hb => by rw [value b hb]))

/-! ## Formal polynomials -/

theorem of_mvPolynomial {p : MvPolynomial V K} (deg : ∀ v, p.degreeOf v ≤ e v) :
    DegreesLE e fun η => MvPolynomial.eval η p :=
  fun v η => (degreeLE_eval ((p.natDegree_restrictAxis_le η v).trans (deg v))).congr (p.eval_restrictAxis η v)

theorem exists_mvPolynomial [Infinite K] [Fintype V] (h : DegreesLE e F) :
    ∃ p : MvPolynomial V K, (∀ v, p.degreeOf v ≤ e v) ∧ ∀ η, MvPolynomial.eval η p = F η := by
  classical
  choose S card using fun v => Infinite.exists_subset_card_eq K (e v + 1)
  let p := MvPolynomial.lowDegreeExtension S F
  have deg (v : V) : p.degreeOf v ≤ e v := (MvPolynomial.degreeOf_lowDegreeExtension_le S F v).trans (by simp [card])
  -- The polynomial agrees with `F` on a grid, and the variables `R` leave the grid one at a time.
  suffices ∀ (R : Finset V) (η : V → K), (∀ v ∉ R, η v ∈ S v) → MvPolynomial.eval η p - F η = 0 from
    ⟨p, deg, fun η => sub_eq_zero.1 (this univ η (by simp))⟩
  intro R η grid
  induction R using Finset.induction_on generalizing η with
  | empty => exact sub_eq_zero.2 (MvPolynomial.eval_lowDegreeExtension_of_mem S F (by simpa using grid))
  | insert v R _ ih =>
    simpa using ((of_mvPolynomial deg).sub h v η).eq_zero (A := S v) (by simp [card])
      (fun a ha => ih _ fun w hw => by by_cases h : w = v <;> simp [h, ha, hw, grid]) (η v)

end DegreesLE
end DegreeFalls.Curve
