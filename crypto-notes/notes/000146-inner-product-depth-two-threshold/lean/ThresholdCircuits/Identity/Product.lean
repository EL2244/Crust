import Mathlib

/-!
# The generating product

The points `a, b, c, d` are numbered `0, 1, 2, 3`, and each has `n` variables. The product `F` has one factor for each
pair of points: a `wire` for each diagonal of the square, and a `side` for each side. It is really a power series, but
we only need it to a finite order, so every geometric series is cut off after `D` terms.
-/

noncomputable section

namespace ThresholdCircuits.Identity

open Finset

/-- The four points. -/
abbrev Point : Type := Fin 4

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (D : ℕ)

/-- The first `D` terms of `1 / (1 - s)`. -/
def geom (s : R) : R := ∑ i ∈ range D, s ^ i

/-- Either `1 / (1 - s)` or `1 - s`. -/
def factor : Bool → R → R
  | true, s => geom D s
  | false, s => 1 - s

/-- The fraction `u (v' - v) / ((1 - u) (1 + v))`. -/
def sideTerm (u v v' : R) : R := u * (v' - v) * geom D u * geom D (-v)

/-- The factor for a side of the square. It is `1` if `v = v'`. -/
def side (q : Bool) (u v v' : Fin n → R) : R := ∏ i, ∏ k, factor D q (sideTerm D (u i) (v k) (v' k))

/-- The factor for a diagonal. It is the product in the dual Cauchy identity, which pairs conjugate partitions. -/
def wire (u v : Fin n → R) : R := ∏ i, ∏ k, (1 - u i * v k)

/-- The four factors that cross the cut `ad | bc`. -/
def middle (q : Bool) (u v : Point → Fin n → R) : R :=
  wire (u 0) (v 2) * wire (u 1) (v 3) * side D q (v 0) (v 1) (u 1) * side D q (v 2) (v 3) (u 3)

/-- The product of all six factors. We will take `v = y u`, for a further variable `y`. -/
def F (q : Bool) (u v : Point → Fin n → R) : R :=
  side D (!q) (u 0) (u 3) (v 3) * (side D (!q) (u 2) (u 1) (v 1) * middle D q u v)

variable {D}

theorem geom_mul (s : R) : geom D s * (1 - s) = 1 - s ^ D := geom_sum_mul_neg s D

theorem factor_zero (hD : 0 < D) (q : Bool) : factor D q (0 : R) = 1 := by
  cases q
  · exact sub_zero 1
  · simpa [factor, zero_pow hD.ne'] using geom_mul (D := D) (0 : R)

/-- At `y = 1` only the two wires are left. -/
theorem F_self (hD : 0 < D) (q : Bool) (u : Point → Fin n → R) : F D q u u = wire (u 0) (u 2) * wire (u 1) (u 3) := by
  simp [F, middle, side, sideTerm, factor_zero hD]

/-- The reflection that exchanges `b` and `d`. -/
def mirror : Point → Point := ![0, 3, 2, 1]

/-- Reflecting the square exchanges the roles of `1` and `y`. -/
theorem F_mirror (y : R) (u : Point → Fin n → R) :
    F D false (fun r => u (mirror r)) (fun r i => y * u (mirror r) i) = F D true (fun r i => y * u r i) u := by
  have ac : wire (u 0) (fun i => y * u 2 i) = wire (fun i => y * u 0 i) (u 2) :=
    prod_congr rfl fun i _ => prod_congr rfl fun k _ => by ring
  have bd : wire (u 3) (fun i => y * u 1 i) = wire (fun i => y * u 1 i) (u 3) :=
    prod_comm.trans (prod_congr rfl fun i _ => prod_congr rfl fun k _ => by ring)
  have : mirror 0 = 0 ∧ mirror 1 = 3 ∧ mirror 2 = 2 ∧ mirror 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [F, middle, this, ac, bd, Bool.not_true, Bool.not_false]
  ring

/-! ## The product is built by ring operations -/

section Hom
variable (φ : R →+* S) (q : Bool)

theorem map_geom (s : R) : φ (geom D s) = geom D (φ s) := by simp only [geom, map_sum, map_pow]

theorem map_factor (s : R) : φ (factor D q s) = factor D q (φ s) := by
  cases q <;> simp only [factor, map_geom, map_sub, map_one]

theorem map_F (u v : Point → Fin n → R) : φ (F D q u v) = F D q (fun r i => φ (u r i)) fun r i => φ (v r i) := by
  simp only [F, middle, side, sideTerm, wire, map_prod, map_factor, map_geom, map_mul, map_sub, map_neg, map_one]

theorem F_pair (u v : Point → Fin n → R) (u' v' : Point → Fin n → S) :
    F D q (fun r i => (u r i, u' r i)) (fun r i => (v r i, v' r i)) = (F D q u v, F D q u' v') := by
  have first := map_F (D := D) (RingHom.fst R S) q (fun r i => (u r i, u' r i)) fun r i => (v r i, v' r i)
  have second := map_F (D := D) (RingHom.snd R S) q (fun r i => (u r i, u' r i)) fun r i => (v r i, v' r i)
  simp only [RingHom.coe_fst, RingHom.coe_snd] at first second
  rw [← first, ← second]

end Hom

variable {A : Subring R} {q : Bool}

theorem geom_mem {s : R} (h : s ∈ A) : geom D s ∈ A := sum_mem fun i _ => pow_mem h i

theorem factor_mem {s : R} (h : s ∈ A) : factor D q s ∈ A := by
  cases q
  · exact sub_mem (one_mem A) h
  · exact geom_mem h

theorem side_mem {u v v' : Fin n → R} (hu : ∀ i, u i ∈ A) (hv : ∀ i, v i ∈ A) (hv' : ∀ i, v' i ∈ A) :
    side D q u v v' ∈ A :=
  prod_mem fun i _ => prod_mem fun k _ => factor_mem <|
    mul_mem (mul_mem (mul_mem (hu i) (sub_mem (hv' k) (hv k))) (geom_mem (hu i))) (geom_mem (neg_mem (hv k)))

theorem wire_mem {u v : Fin n → R} (hu : ∀ i, u i ∈ A) (hv : ∀ i, v i ∈ A) : wire u v ∈ A :=
  prod_mem fun i _ => prod_mem fun k _ => sub_mem (one_mem A) (mul_mem (hu i) (hv k))

theorem F_mem {u v : Point → Fin n → R} (hu : ∀ r i, u r i ∈ A) (hv : ∀ r i, v r i ∈ A) : F D q u v ∈ A :=
  mul_mem (side_mem (hu 0) (hu 3) (hv 3)) <| mul_mem (side_mem (hu 2) (hu 1) (hv 1)) <|
    mul_mem (mul_mem (mul_mem (wire_mem (hu 0) (hv 2)) (wire_mem (hu 1) (hv 3))) (side_mem (hv 0) (hv 1) (hu 1)))
      (side_mem (hv 2) (hv 3) (hu 3))

end ThresholdCircuits.Identity
