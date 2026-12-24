import ThresholdCircuits.Identity.Product

/-!
# Only one power series crosses the cut

After the substitution `t ↦ (1 + t) / (1 + y t)` at `b` and `d`, the four factors that cross the cut `ad | bc` all
become products of terms `(1 - y s t) ^ (±1)`. So the points `a` and `d` enter them only through one power series `H`,
which is evaluated at multiples of `y` that depend on `b` and `c`. We work in a ring where `y ^ D = 0`, so that the
geometric series are true inverses.
-/

noncomputable section

namespace ThresholdCircuits.Identity

open Finset Polynomial

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (D : ℕ)

/-- The fraction `(1 + t) / (1 + y t)`. -/
def ratio (y t : R) : R := (1 + t) * geom D (-(y * t))

/-- The series `H` at the point `z` if `r` is true, and its inverse otherwise. -/
def H (q r : Bool) (y : R) (a d : Fin n → R) (z : R) : R :=
  ∏ i, factor D r (a i * z) * factor D (r == !q) (ratio D y (d i) * z) * factor D (r == q) z

/-- The series `H` itself. -/
def series (q : Bool) (y : R) (a d : Fin n → R) : R[X] := H D q true (C y) (fun i => C (a i)) (fun i => C (d i)) X

variable {D} {q : Bool} {y : R} {a d : Fin n → R}

theorem map_H (φ : R →+* S) (r : Bool) (z : R) :
    φ (H D q r y a d z) = H D q r (φ y) (fun i => φ (a i)) (fun i => φ (d i)) (φ z) := by
  simp only [H, ratio, map_prod, map_factor, map_geom, map_mul, map_add, map_neg, map_one]

theorem eval_series (z : R) : (series D q y a d).eval z = H D q true y a d z :=
  (map_H (evalRingHom z) true X).trans (by simp)

theorem coeff_series_zero (hD : 0 < D) : (series D q y a d).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero, eval_series, H, factor_zero hD]

theorem ratio_mem {A : Subring R} {t : R} (hy : y ∈ A) (ht : t ∈ A) : ratio D y t ∈ A :=
  mul_mem (add_mem (one_mem A) ht) (geom_mem (neg_mem (mul_mem hy ht)))

theorem coeff_series_mem {A : Subring R} (hy : y ∈ A) (ha : ∀ i, a i ∈ A) (hd : ∀ i, d i ∈ A) (k : ℕ) :
    (series D q y a d).coeff k ∈ A := by
  have : (series D q (⟨y, hy⟩ : A) (fun i => ⟨_, ha i⟩) fun i => ⟨_, hd i⟩).map A.subtype = series D q y a d :=
    (map_H (mapRingHom A.subtype) true X).trans (by simp [series])
  rw [← this, coeff_map]
  exact Subtype.property _

variable (hy : y ^ D = 0)
include hy

theorem geom_inv {s : R} (hs : y ∣ s) : geom D s * (1 - s) = 1 := by
  obtain ⟨t, rfl⟩ := hs
  rw [geom_mul, mul_pow, hy, zero_mul, sub_zero]

theorem factor_inv (q : Bool) {s : R} (hs : y ∣ s) : factor D (!q) s * factor D q s = 1 := by
  cases q
  · exact geom_inv hy hs
  · exact (mul_comm _ _).trans (geom_inv hy hs)

/-- A factor of a side, after the substitution. -/
theorem side_factor (q : Bool) (a b : R) :
    factor D q (sideTerm D (y * a) (y * b) b) = factor D q (y * a * ratio D y b) * factor D (!q) (y * a) := by
  have g1 := geom_inv hy (s := y * a) ⟨a, rfl⟩
  have g2 := geom_inv hy (s := -(y * b)) ⟨-b, by ring⟩
  have g3 := geom_inv hy (s := sideTerm D (y * a) (y * b) b)
    ((((dvd_mul_right y a).mul_right _).mul_right _).mul_right _)
  have g4 := geom_inv hy (s := y * a * ratio D y b) ((dvd_mul_right y a).mul_right _)
  have e : (1 - sideTerm D (y * a) (y * b) b) * (1 - y * a) = 1 - y * a * ratio D y b := by
    unfold sideTerm ratio
    linear_combination (-(y * a * (b - y * b) * geom D (-(y * b)))) * g1 + y * a * g2
  generalize sideTerm D (y * a) (y * b) b = m at *
  generalize y * a * ratio D y b = s at *
  generalize y * a = u at *
  cases q
  · show 1 - m = (1 - s) * geom D u
    linear_combination geom D u * e - (1 - m) * g1
  · show geom D m = geom D s * (1 - u)
    linear_combination (-geom D m) * g4 + geom D s * (1 - u) * g3 - geom D m * geom D s * e

/-- A factor of the wire `bd`, after the substitution. -/
theorem wire_factor (b d : R) : 1 - b * (y * d) = factor D false (ratio D y d * (y * ratio D y b)) *
    factor D true (y * ratio D y b) * factor D true (ratio D y d * y) * factor D false y := by
  have g1 := geom_inv hy (s := -(y * b)) ⟨-b, by ring⟩
  have g2 := geom_inv hy (s := -(y * d)) ⟨-d, by ring⟩
  have g3 := geom_inv hy (s := y * ratio D y b) ⟨_, rfl⟩
  have g4 := geom_inv hy (s := ratio D y d * y) ⟨_, mul_comm _ _⟩
  rw [show 1 - y * ratio D y b = (1 - y) * geom D (-(y * b)) by unfold ratio; linear_combination (-1) * g1] at g3
  rw [show 1 - ratio D y d * y = (1 - y) * geom D (-(y * d)) by unfold ratio; linear_combination (-1) * g2] at g4
  show _ = (1 - _) * geom D _ * geom D _ * (1 - y)
  rw [show 1 - ratio D y d * (y * ratio D y b) = (1 - y) * (1 - y * b * d) * geom D (-(y * b)) * geom D (-(y * d)) by
    unfold ratio; linear_combination (-1) * g1 - geom D (-(y * b)) * (1 + y * b) * g2]
  linear_combination (-(1 - y * b * d)) * g3 -
    (1 - y * b * d) * (geom D (y * ratio D y b) * ((1 - y) * geom D (-(y * b)))) * g4

/-- **The factors across the cut are a product of values of `H` and of its inverse.** -/
theorem middle_eq (q : Bool) (u : Point → Fin n → R) : middle D q u (fun r i => y * u r i) =
    ∏ k, H D q false y (u 0) (u 3) (y * u 2 k) * H D q q y (u 0) (u 3) (y * ratio D y (u 1 k)) *
      H D q (!q) y (u 0) (u 3) (y * 1) := by
  simp only [middle, H, wire, side]
  rw [prod_comm (f := fun i k => 1 - u 0 i * (y * u 2 k)),
    prod_comm (f := fun i k => factor D q (sideTerm D (y * u 0 i) (y * u 1 k) (u 1 k)))]
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => prod_congr rfl fun i _ => ?_
  rw [side_factor hy, side_factor hy, wire_factor hy (u 1 k) (u 3 i), mul_one,
    show 1 - u 0 i * (y * u 2 k) = factor D false (u 0 i * (y * u 2 k)) from rfl,
    show y * u 0 i * ratio D y (u 1 k) = u 0 i * (y * ratio D y (u 1 k)) by ring,
    mul_comm (y * u 2 k) (ratio D y (u 3 i)), mul_comm y (u 0 i)]
  have signs : ∀ q : Bool, (false == !q) = q ∧ (false == q) = (!q) ∧ (q == !q) = false ∧
    ((!q) == q) = false := by decide
  simp only [signs q, beq_self_eq_true]
  ring

theorem H_false_mul (t : R) : H D q false y a d (y * t) * H D q true y a d (y * t) = 1 := by
  rw [H, H, ← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  have signs : ∀ q : Bool, (false == q) = !(true == q) := by decide
  rw [mul_mul_mul_comm, mul_mul_mul_comm (factor D false _), signs, signs, factor_inv hy _ (dvd_mul_right y t),
    factor_inv hy _ ((dvd_mul_right y t).mul_left _), mul_one, mul_one]
  exact factor_inv hy true ((dvd_mul_right y t).mul_left _)

/-- The inverse of `H` is a polynomial in `H`. So a ring contains the factors across the cut as soon as it contains `y`,
the variables at `b` and `c`, and the values of `H`. -/
theorem middle_mem (hD : 0 < D) {E : Subring R} {u : Point → Fin n → R} (Ey : y ∈ E) (hb : ∀ i, u 1 i ∈ E)
    (hc : ∀ i, u 2 i ∈ E) (hH : ∀ t ∈ E, H D q true y (u 0) (u 3) (y * t) ∈ E) :
    middle D q u (fun r i => y * u r i) ∈ E := by
  have both (r) {t} (ht : t ∈ E) : H D q r y (u 0) (u 3) (y * t) ∈ E := by
    cases r
    · have dvd := sub_dvd_eval_sub 0 (y * t) (series D q y (u 0) (u 3))
      rw [← coeff_zero_eq_eval_zero, coeff_series_zero hD, eval_series] at dvd
      have inverse := geom_inv hy (dvd_trans ⟨-t, by ring⟩ dvd)
      rw [sub_sub_cancel, mul_comm] at inverse
      rw [left_inv_eq_right_inv (H_false_mul hy t) inverse]
      exact geom_mem (sub_mem (one_mem E) (hH t ht))
    · exact hH t ht
  rw [middle_eq hy]
  exact prod_mem fun k _ => mul_mem (mul_mem (both _ (hc k)) (both _ (ratio_mem Ey (hb k)))) (both _ (one_mem E))

end ThresholdCircuits.Identity
