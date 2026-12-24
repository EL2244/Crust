import DeterminantPCP.Curve.Background
import DeterminantPCP.Curve.Forms

/-!
# The torsion points of a Drinfeld module

Let `k` be algebraically closed of characteristic 2, let `ℓ` be a power of 2, and put `q = ℓ²`. The map

  `φ(v) = v + t v^ℓ + (1 + t) v^q`

is additive. Its *torsion points of level `n`* are the series that `n` applications of `φ` send to zero. There are `q ^ n`
of them, and their reciprocals are the functions from which the code is made. The coefficient of `v` in `φ` is 1. So by
Newton's identities the reciprocals of the preimages of `y` add up to `1 / y`, and the power sums of the reciprocals of
the torsion points are polynomials in `t` of low degree.
-/

noncomputable section

namespace DeterminantPCP.Curve

open Finset
open PowerSeries (constantCoeff)
open scoped PowerSeries

/-- `ℓ` is a power of 2, and at least 4. -/
class Admissible (ℓ : ℕ) : Prop where
  power : ∃ j, ℓ = 2 ^ j
  large : 4 ≤ ℓ

variable {k : Type} [Field k] [CharP k 2] (ℓ : ℕ) [hℓ : Admissible ℓ] {n n' : ℕ} {v v' y : k⟦X⟧}

scoped instance : CharP k⟦X⟧ 2 := charP_of_injective_algebraMap' k 2

section CharTwo

variable {R : Type} [CommRing R] [CharP R 2]

theorem add_pow_ell (a b : R) : (a + b) ^ ℓ = a ^ ℓ + b ^ ℓ := by
  obtain ⟨j, rfl⟩ := hℓ.power
  exact add_pow_char_pow ..

theorem add_pow_q (a b : R) : (a + b) ^ ℓ ^ 2 = a ^ ℓ ^ 2 + b ^ ℓ ^ 2 := by
  simp only [pow_two, pow_mul, add_pow_ell ℓ]

theorem cast_ell : (ℓ : R) = 0 := by
  obtain ⟨⟨_ | j, rfl⟩, large⟩ := hℓ
  exacts [by omega, (CharP.cast_eq_zero_iff R 2 _).2 (dvd_pow_self 2 j.succ_ne_zero)]

theorem ell_bounds : 4 ≤ ℓ ∧ ℓ < ℓ ^ 2 := ⟨hℓ.large, by nlinarith [hℓ.large]⟩

end CharTwo

/-- The Drinfeld module. It has `φ 1 = 0`, and at `t = 0` it is `v ↦ v + v^q`. -/
def φ : k⟦X⟧ →+ k⟦X⟧ :=
  .mk' (fun v => v + t * v ^ ℓ + (1 + t) * v ^ ℓ ^ 2) fun a b => by rw [add_pow_ell ℓ, add_pow_q ℓ]; ring

theorem φ_apply (v : k⟦X⟧) : φ ℓ v = v + t * v ^ ℓ + (1 + t) * v ^ ℓ ^ 2 := rfl

theorem φ_one : φ ℓ (1 : k⟦X⟧) = 0 := by
  simp only [φ_apply, one_pow, mul_one, CharTwo.add_self_eq_zero]

/-- `φ` is linear over the field with `ℓ` elements. -/
theorem iterate_φ_smul {a : k} (ha : a ^ ℓ = a) (n : ℕ) (v : k⟦X⟧) : (φ ℓ)^[n] (a • v) = a • (φ ℓ)^[n] v := by
  refine Function.Commute.iterate_left (g := (a • ·)) (fun v => ?_) n v
  simp only [φ_apply, PowerSeries.smul_eq_C_mul, pow_two, pow_mul, mul_pow, ← map_pow, ha]
  ring

/-- At `t = 0`, the map `v ↦ v + φ v` is the Frobenius map of the field with `q` elements. -/
theorem constantCoeff_add_φ (v : k⟦X⟧) : constantCoeff (v + φ ℓ v) = constantCoeff v ^ ℓ ^ 2 := by
  simp [φ_apply, ← add_assoc, CharTwo.add_self_eq_zero]

/-! ## The iterates as polynomials -/

section Polynomial

open Polynomial

variable (k) in
/-- The polynomial `φⁿ(X) / X`. -/
def division : ℕ → Polynomial k⟦X⟧
  | 0 => 1
  | n + 1 => division n + C t * X ^ (ℓ - 1) * division n ^ ℓ + C (1 + t) * X ^ (ℓ ^ 2 - 1) * division n ^ ℓ ^ 2

theorem iterate_φ (n : ℕ) (v : k⟦X⟧) : (φ ℓ)^[n] v = v * (division k ℓ n).eval v := by
  have := ell_bounds ℓ
  induction n with
  | zero => simp [division]
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, φ_apply, division, eval_add, eval_mul, eval_pow, eval_C, eval_X, mul_pow]
    rw [← mul_pow_sub_one (n := ℓ) (by omega) v, ← mul_pow_sub_one (n := ℓ ^ 2) (by omega) v]
    ring

omit [CharP k 2] in
theorem division_coeff_zero (n : ℕ) : (division k ℓ n).coeff 0 = 1 := by
  have := ell_bounds ℓ
  induction n with
  | zero => simp [division]
  | succ n ih =>
    simp only [division, coeff_add, mul_coeff_zero, coeff_X_pow, ih]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    ring

omit [CharP k 2] in
theorem natDegree_division_lt (n : ℕ) : (division k ℓ n).natDegree < (ℓ ^ 2) ^ n := by
  have := ell_bounds ℓ
  induction n with
  | zero => simp [division]
  | succ n ih =>
    have term (c : k⟦X⟧) (e : ℕ) (pos : 0 < e) (le : e ≤ ℓ ^ 2) :
        (C c * X ^ (e - 1) * division k ℓ n ^ e).natDegree < (ℓ ^ 2) ^ (n + 1) := by
      refine (natDegree_mul_le.trans (add_le_add (natDegree_C_mul_X_pow_le _ _) natDegree_pow_le)).trans_lt ?_
      have := Nat.mul_le_mul le (Nat.succ_le_of_lt ih)
      rw [Nat.mul_succ, ← pow_succ'] at this
      omega
    refine (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
    exacts [by simpa using term 1 1 one_pos (by omega), term _ _ (by omega) (by omega), term _ _ (by omega) le_rfl]

omit [CharP k 2] in
/-- Each factor `t` comes with at least `ℓ - 1` factors `X`. -/
theorem hasWeight_division (n : ℕ) : ∀ i, HasWeight (ℓ - 1) i ((division k ℓ n).coeff i) := by
  have := ell_bounds ℓ
  let S : Subsemiring (Polynomial k⟦X⟧) :=
    { carrier := {P | ∀ i, HasWeight (ℓ - 1) i (P.coeff i)}
      zero_mem' _ := by rw [coeff_zero]; exact .zero
      one_mem' _ := by rw [coeff_one]; split_ifs; exacts [.one, .zero]
      add_mem' h h' i := by rw [coeff_add]; exact (h i).add (h' i)
      mul_mem' h h' i := by
        rw [coeff_mul]
        exact .sum _ fun p hp => ((h p.1).mul (h' p.2)).mono (HasAntidiagonal.mem_antidiagonal.1 hp).le }
  have term {c : k⟦X⟧} {e : ℕ} (h : HasWeight (ℓ - 1) e c) : C c * X ^ e ∈ S := fun i => by
    rw [coeff_C_mul_X_pow]
    split_ifs with eq
    exacts [eq ▸ h, .zero]
  show division k ℓ n ∈ S
  induction n with
  | zero => exact S.one_mem
  | succ n ih =>
    exact S.add_mem (S.add_mem ih (S.mul_mem (term .var) (S.pow_mem ih _)))
      (S.mul_mem (term (HasWeight.one.add (HasWeight.var.mono (by omega)))) (S.pow_mem ih _))

omit [CharP k 2] in
theorem natDegree_equation_le (n : ℕ) (y : k⟦X⟧) : (X * division k ℓ n - C y).natDegree ≤ (ℓ ^ 2) ^ n := by
  have := natDegree_division_lt (k := k) ℓ n
  rw [natDegree_sub_C]
  exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)

theorem mem_roots_equation : v ∈ (X * division k ℓ n - C y).roots ↔ (φ ℓ)^[n] v = y := by
  rw [mem_roots fun h => by simpa [division_coeff_zero, coeff_C] using congrArg (coeff · 1) h]
  simp [iterate_φ, sub_eq_zero]

open Classical in
/-- The solutions of `φⁿ(v) = y`. -/
def fiber (n : ℕ) (y : k⟦X⟧) : Finset k⟦X⟧ := (X * division k ℓ n - C y).roots.toFinset

variable {ℓ} in
theorem mem_fiber : v ∈ fiber ℓ n y ↔ (φ ℓ)^[n] v = y := by
  classical
  rw [fiber, Multiset.mem_toFinset, mem_roots_equation]

omit [CharP k 2] in
theorem card_fiber_le (n : ℕ) (y : k⟦X⟧) : #(fiber ℓ n y) ≤ (ℓ ^ 2) ^ n := by
  classical
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_equation_le ℓ n y))

variable (k) in
/-- The torsion points of level `n`. -/
abbrev torsion (n : ℕ) : Finset k⟦X⟧ := fiber ℓ n 0

variable {ℓ} in
theorem isUnit_of_mem_torsion (hv : v ∈ torsion k ℓ n) (nonzero : v ≠ 0) : IsUnit v := by
  rw [mem_fiber, iterate_φ, mul_eq_zero] at hv
  obtain ⟨P, hP⟩ := dvd_iff_isRoot.2 (hv.resolve_left nonzero)
  have one := division_coeff_zero (k := k) ℓ n
  exact isUnit_of_dvd_one ⟨-P.coeff 0, by simpa [hP] using one.symm⟩

omit [CharP k 2] in
/-- An equation `a ^ e + a = c` has no repeated roots if `e` is zero in the field. -/
theorem exists_roots [IsAlgClosed k] {e : ℕ} (two : 2 ≤ e) (zero : (e : k) = 0) (c : k) :
    ∃ s : Finset k, #s = e ∧ ∀ a ∈ s, a ^ e + a = c := by
  classical
  refine ⟨(X ^ e + X - C c).roots.toFinset, ?_, fun a ha => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots_of_derivative fun a _ => by simp [derivative_X_pow, zero]),
      IsAlgClosed.card_roots_eq_natDegree, natDegree_sub_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X, natDegree_X_pow]
  · simpa [sub_eq_zero] using isRoot_of_mem_roots (Multiset.mem_toFinset.1 ha)

end Polynomial

/-! ## The torsion points form a module -/

section

variable {ℓ}

theorem zero_mem_torsion : 0 ∈ torsion k ℓ n := mem_fiber.2 (iterate_map_zero ..)

theorem one_mem_torsion : 1 ∈ torsion k ℓ 1 := mem_fiber.2 (φ_one ℓ)

theorem add_mem_fiber (hv : v ∈ fiber ℓ n y) (hv' : v' ∈ torsion k ℓ n) : v + v' ∈ fiber ℓ n y := by
  rw [mem_fiber, iterate_map_add, mem_fiber.1 hv, mem_fiber.1 hv', add_zero]

theorem smul_mem_torsion {a : k} (ha : a ^ ℓ = a) (hv : v ∈ torsion k ℓ n) : a • v ∈ torsion k ℓ n := by
  rw [mem_fiber, iterate_φ_smul ℓ ha, mem_fiber.1 hv, smul_zero]

theorem mem_fiber_trans (hv : v ∈ fiber ℓ n v') (hv' : v' ∈ fiber ℓ n' y) : v ∈ fiber ℓ (n + n') y := by
  rw [mem_fiber, add_comm, Function.iterate_add_apply, mem_fiber.1 hv, mem_fiber.1 hv']

theorem mem_fiber_succ : v ∈ fiber ℓ (n + 1) y ↔ φ ℓ v ∈ fiber ℓ n y := by
  rw [mem_fiber, mem_fiber, Function.iterate_succ_apply]

theorem torsion_mono (le : n ≤ n') (hv : v ∈ torsion k ℓ n) : v ∈ torsion k ℓ n' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  exact mem_fiber_trans hv zero_mem_torsion

/-- The solutions of `φⁿ(v) = y` have distinct constant terms. -/
theorem constantCoeff_injOn_fiber : Set.InjOn (fun v : k⟦X⟧ => constantCoeff v) (fiber ℓ n y) := fun v hv w hw same => by
  by_contra ne
  have difference : v - w ∈ torsion k ℓ n := by
    rw [mem_fiber, iterate_map_sub, mem_fiber.1 hv, mem_fiber.1 hw, sub_self]
  have unit := PowerSeries.isUnit_iff_constantCoeff.1 (isUnit_of_mem_torsion difference (sub_ne_zero.2 ne))
  exact unit.ne_zero (by rw [map_sub, sub_eq_zero]; exact same)

theorem φ_mem_torsion (hv : v ∈ torsion k ℓ n) : φ ℓ v ∈ torsion k ℓ n := mem_fiber_succ.1 (torsion_mono n.le_succ hv)

end

/-! ## Counting the torsion points, and summing their reciprocals -/

open Polynomial in
/-- By Hensel's lemma, a solution of `φ v = y` at `t = 0` extends to a power series. -/
theorem exists_lift {a : k} (ha : a ^ ℓ ^ 2 + a = y.constantCoeff) : ∃ v : k⟦X⟧, v.constantCoeff = a ∧ φ ℓ v = y := by
  have := ell_bounds ℓ
  let P : k⟦X⟧[X] := X ^ ℓ ^ 2 + C (1 + t)⁻¹ * (C t * X ^ ℓ + X - C y)
  have monic : P.Monic := monic_X_pow_add <|
    (degree_le_of_natDegree_le (n := ℓ) (by compute_degree; omega)).trans_lt (Nat.cast_lt.2 this.2)
  obtain ⟨v, root, close⟩ := HenselianRing.is_henselian (I := .span {t}) P monic (PowerSeries.C a)
    (by simp [P, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, ← ha])
    (.map _ (by simp [P, PowerSeries.isUnit_iff_constantCoeff, derivative_X_pow, cast_ell ℓ]))
  refine ⟨v, by simpa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, sub_eq_zero] using close, ?_⟩
  have equation : v ^ ℓ ^ 2 + (1 + t)⁻¹ * (t * v ^ ℓ + v - y) = 0 := by simpa [P] using root
  rw [φ_apply]
  linear_combination (1 + t) * equation - (t * v ^ ℓ + v - y) * PowerSeries.mul_inv_cancel (1 + t : k⟦X⟧) (by simp)

variable [IsAlgClosed k]

theorem le_card_fiber_one (y : k⟦X⟧) : ℓ ^ 2 ≤ #(fiber ℓ 1 y) := by
  have := ell_bounds ℓ
  obtain ⟨s, size, roots⟩ := exists_roots (e := ℓ ^ 2) (by omega) (by simp [cast_ell ℓ]) (constantCoeff y)
  refine size ▸ card_le_card_of_surjOn constantCoeff fun a ha => ?_
  obtain ⟨v, start, solves⟩ := exists_lift ℓ (roots a ha)
  exact ⟨v, mem_fiber.2 solves, start⟩

/-- All the roots of `φⁿ(v) = y` are power series. In other words, the curve splits completely over `t = 0`. -/
theorem card_fiber (n : ℕ) (y : k⟦X⟧) : #(fiber ℓ n y) = (ℓ ^ 2) ^ n := by
  classical
  refine (card_fiber_le ℓ n y).antisymm ?_
  induction n with
  | zero => exact card_pos.2 ⟨y, mem_fiber.2 rfl⟩
  | succ n ih =>
    rw [pow_succ']
    refine (Nat.mul_le_mul_left _ ih).trans (mul_card_image_le_card_of_maps_to (f := φ ℓ) (fun v => mem_fiber_succ.1) _
      fun z hz => (le_card_fiber_one ℓ z).trans (card_le_card fun v hv => ?_))
    obtain rfl : φ ℓ v = z := mem_fiber.1 hv
    exact mem_filter.2 ⟨mem_fiber_succ.2 hz, rfl⟩

theorem fiber_nonempty (n : ℕ) (y : k⟦X⟧) : (fiber ℓ n y).Nonempty := by
  have := ell_bounds ℓ
  rw [← card_pos, card_fiber]
  exact pow_pos (by omega) n

/-- The reciprocals of the preimages of `y` add up to the reciprocal of `y`. -/
theorem sum_inverse_fiber (n : ℕ) (hy : IsUnit y) : ∑ v ∈ fiber ℓ n y, Ring.inverse v = Ring.inverse y := by
  have first := newton (Q := Polynomial.X * division k ℓ n - Polynomial.C y) (s := fiber ℓ n y)
    (fun v hv => Polynomial.isRoot_of_mem_roots ((mem_roots_equation ℓ).2 (mem_fiber.1 hv)))
    (by rw [card_fiber]; exact natDegree_equation_le ℓ n y)
    (fun v hv => isUnit_of_dvd_unit ⟨_, (mem_fiber.1 hv).symm.trans (iterate_φ ℓ n v)⟩ hy) 0
  have one : 1 = y * ∑ v ∈ fiber ℓ n y, Ring.inverse v := by simpa [division_coeff_zero] using first
  rw [← Ring.inverse_mul_cancel_left y (∑ v ∈ fiber ℓ n y, Ring.inverse v) hy, ← one, mul_one]

/-- The power sums of the reciprocals of the torsion points are polynomials in `t`, if `t` is given the weight `ℓ - 1`. -/
theorem hasWeight_powerSum (n e : ℕ) : HasWeight (ℓ - 1) e (∑ v ∈ torsion k ℓ n, Ring.inverse v ^ e) := by
  classical
  suffices HasWeight (ℓ - 1) e (∑ v ∈ (torsion k ℓ n).erase 0, Ring.inverse v ^ e) by
    rw [← sum_erase_add _ _ zero_mem_torsion]
    refine this.add ?_
    cases e <;> simp [HasWeight.zero, HasWeight.one]
  induction e using Nat.strong_induction_on with | _ e ih => ?_
  obtain _ | e := e
  · exact .sum _ fun _ _ => by rw [pow_zero]; exact .one
  have identity := newton (Q := division k ℓ n) (s := (torsion k ℓ n).erase 0)
    (fun v hv => by simpa [iterate_φ, ne_of_mem_erase hv] using mem_fiber.1 (mem_of_mem_erase hv))
    (by rw [card_erase_of_mem zero_mem_torsion, card_fiber]; exact Nat.le_sub_one_of_lt (natDegree_division_lt ℓ n))
    (fun v hv => isUnit_of_mem_torsion (mem_of_mem_erase hv) (ne_of_mem_erase hv)) e
  rw [Polynomial.coeff_derivative, sum_range_succ', division_coeff_zero, one_mul, Nat.sub_zero] at identity
  have last := (hasWeight_division (k := k) ℓ n (e + 1)).mul ((HasWeight.natCast (m := 0) e).add .one)
  have lower := HasWeight.sum (m := e + 1) (range e) fun i hi =>
    ((hasWeight_division (k := k) ℓ n (i + 1)).mul (ih (e + 1 - (i + 1)) (by omega))).mono
      (by have := mem_range.1 hi; omega)
  convert (last.add lower).neg using 1
  linear_combination identity

end DeterminantPCP.Curve
