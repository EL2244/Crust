import Mathlib
/-!
Integer power series, ordered coefficient by coefficient. A series x ≥ 0 counts edges or paths by length, and c* counts
the strings of loops c. The polynomials are a subring, `polys`, so that a graph and its series of paths have the same
type.
-/
namespace ShiftConjugacy
open PowerSeries Finset Filter
noncomputable section

/-- Power series in t with integer coefficients. The variable t is written `X`. -/
abbrev Series := PowerSeries ℤ

/-! ## Truncation and the series c* -/

section ring
variable {R : Type} [CommRing R] {x y c : R⟦X⟧} {n k : ℕ}

theorem coeff_mul_range (x y : R⟦X⟧) (k : ℕ) :
    coeff k (x * y) = ∑ i ∈ range (k + 1), coeff i x * coeff (k - i) y := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i x * coeff j y)]

theorem const_of_dvd (h : X ^ n ∣ x) (hn : 1 ≤ n) : constantCoeff x = 0 := by
  simpa using X_pow_dvd_iff.1 h 0 hn

theorem coeff_congr (h : X ^ n ∣ x - y) (hk : k < n) : coeff k x = coeff k y := by
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 h k hk

theorem coeff_mul_of_dvd (h : X ^ n ∣ x) (y : R⟦X⟧) : coeff n (x * y) = coeff n x * constantCoeff y := by
  obtain ⟨z, rfl⟩ := h
  simp [mul_assoc, coeff_X_pow_mul']

/-- The part of degree below `K`. -/
def truncate (K : ℕ) (x : R⟦X⟧) : R⟦X⟧ := trunc K x

theorem coeff_truncate (K k : ℕ) (x : R⟦X⟧) : coeff k (truncate K x) = if k < K then coeff k x else 0 := by
  rw [truncate, Polynomial.coeff_coe, coeff_trunc]

theorem coeff_sub_truncate (K k : ℕ) (x : R⟦X⟧) : coeff k (x - truncate K x) = if k < K then 0 else coeff k x := by
  rw [map_sub, coeff_truncate]; split_ifs <;> simp

theorem dvd_sub_truncate (K : ℕ) (x : R⟦X⟧) : X ^ K ∣ x - truncate K x :=
  X_pow_dvd_iff.2 fun k hk => by rw [coeff_sub_truncate, ite_eq_left hk]

theorem const_truncate (K : ℕ) (h : constantCoeff x = 0) : constantCoeff (truncate K x) = 0 := by
  simpa [h] using coeff_truncate K 0 x

/-- The series c* = 1 + c + c^2 + ..., for c without constant term. -/
def geomSeries (c : R⟦X⟧) : R⟦X⟧ := invOfUnit (1 - c) 1

theorem mul_geomSeries (hc : constantCoeff c = 0) : (1 - c) * geomSeries c = 1 := mul_invOfUnit _ _ (by simp [hc])

/-- A string of `n` or more loops has length at least `n`. -/
theorem dvd_geomSeries_sub (hc : constantCoeff c = 0) (n : ℕ) : X ^ n ∣ geomSeries c - ∑ i ∈ range n, c ^ i :=
  (pow_dvd_pow_of_dvd (X_dvd_iff.2 hc) n).trans ⟨geomSeries c, by
    linear_combination (∑ i ∈ range n, c ^ i) * mul_geomSeries hc - geomSeries c * mul_neg_geom_sum c n⟩

theorem geomSeries_eq (hc : constantCoeff c = 0) : geomSeries c = 1 + c * geomSeries c := by
  linear_combination mul_geomSeries hc

theorem eq_geomSeries (hc : constantCoeff c = 0) (h : (1 - c) * x = 1) : x = geomSeries c := by
  linear_combination geomSeries c * h - x * mul_geomSeries hc

@[simp] theorem geomSeries_zero : geomSeries (0 : R⟦X⟧) = 1 := by simpa using geomSeries_eq (c := (0 : R⟦X⟧)) (by simp)

@[simp] theorem const_geomSeries (c : R⟦X⟧) : constantCoeff (geomSeries c) = 1 := by simp [geomSeries]

/-- A string of loops that is not empty is a loop followed by a shorter string. -/
theorem coeff_succ_geomSeries (c : R⟦X⟧) (k : ℕ) :
    coeff (k + 1) (geomSeries c) = ∑ i ∈ range (k + 1), coeff (i + 1) c * coeff (k - i) (geomSeries c) := by
  rw [geomSeries, coeff_invOfUnit, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

end ring

/-! ## The order -/

variable {x y c : Series} {n k : ℕ}

instance : PartialOrder Series where
  le x y := ∀ k, coeff k x ≤ coeff k y
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' k := (h k).trans (h' k)
  le_antisymm _ _ h h' := PowerSeries.ext fun k => le_antisymm (h k) (h' k)

theorem le_iff_coeff : x ≤ y ↔ ∀ k, coeff k x ≤ coeff k y := Iff.rfl

theorem nonneg_iff_coeff : 0 ≤ x ↔ ∀ k, 0 ≤ coeff k x := by simp [le_iff_coeff]

theorem coeff_nonneg (h : 0 ≤ x) (k : ℕ) : 0 ≤ coeff k x := nonneg_iff_coeff.1 h k

instance : IsOrderedAddMonoid Series where
  add_le_add_left a b h c k := by simpa using h k

instance : ZeroLEOneClass Series := ⟨nonneg_iff_coeff.2 fun k => by rw [coeff_one]; split_ifs <;> simp⟩

instance : IsOrderedRing Series := IsOrderedRing.of_mul_nonneg fun a b ha hb => nonneg_iff_coeff.2 fun k => by
  rw [coeff_mul]; exact sum_nonneg fun p _ => mul_nonneg (coeff_nonneg ha _) (coeff_nonneg hb _)

@[simp] theorem X_pow_nonneg (n : ℕ) : (0 : Series) ≤ X ^ n :=
  nonneg_iff_coeff.2 fun k => by rw [coeff_X_pow]; split_ifs <;> simp

@[simp] theorem X_nonneg : (0 : Series) ≤ X := pow_one (X : Series) ▸ X_pow_nonneg 1

theorem C_nonneg {a : ℤ} (h : 0 ≤ a) : (0 : Series) ≤ C a :=
  nonneg_iff_coeff.2 fun k => by rw [coeff_C]; split_ifs <;> simp [h]

theorem X_pow_le (hx : 0 ≤ x) (h : 0 < coeff k x) : X ^ k ≤ x := fun j => by
  rw [coeff_X_pow]; split_ifs with hj
  · subst hj; omega
  · exact coeff_nonneg hx j

theorem exists_coeff_pos (hx : 0 ≤ x) (h : x ≠ 0) : ∃ k, 0 < coeff k x := by
  by_contra! hn
  exact h (le_antisymm (fun k => by simpa using hn k) hx)

theorem exists_X_pow_le (hx : 0 ≤ x) (h : x ≠ 0) : ∃ k, X ^ k ≤ x :=
  (exists_coeff_pos hx h).imp fun _ => X_pow_le hx

theorem ne_zero_of_coeff_pos (h : 0 < coeff k x) : x ≠ 0 := by rintro rfl; simp at h

theorem le_coeff_mul (hx : 0 ≤ x) (hy : 0 ≤ y) (i j : ℕ) : coeff i x * coeff j y ≤ coeff (i + j) (x * y) := by
  rw [coeff_mul]
  exact single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 x * coeff p.2 y) (a := (i, j))
    (fun p _ => mul_nonneg (coeff_nonneg hx _) (coeff_nonneg hy _)) (by simp)

instance : IsStrictOrderedRing Series := IsOrderedRing.toIsStrictOrderedRing _

theorem X_pow_pos (n : ℕ) : (0 : Series) < X ^ n := (X_pow_nonneg n).lt_of_ne' (pow_ne_zero n X_ne_zero)

theorem truncate_nonneg (h : 0 ≤ x) (K : ℕ) : 0 ≤ truncate K x :=
  nonneg_iff_coeff.2 fun k => by rw [coeff_truncate]; split_ifs <;> simp [coeff_nonneg h]

theorem geomSeries_nonneg (h : 0 ≤ c) : 0 ≤ geomSeries c := nonneg_iff_coeff.2 fun k => by
  induction k using Nat.case_strong_induction_on with
  | hz => simp
  | hi k ih =>
    rw [coeff_succ_geomSeries]
    exact sum_nonneg fun i _ => mul_nonneg (coeff_nonneg h _) (ih _ (k.sub_le i))

theorem geomSeries_mono (hx : 0 ≤ x) (h : x ≤ y) : geomSeries x ≤ geomSeries y := fun k => by
  induction k using Nat.case_strong_induction_on with
  | hz => simp
  | hi k ih =>
    rw [coeff_succ_geomSeries, coeff_succ_geomSeries]
    exact sum_le_sum fun i _ =>
      mul_le_mul (h _) (ih _ (k.sub_le i)) (coeff_nonneg (geomSeries_nonneg hx) _) (coeff_nonneg (hx.trans h) _)

theorem one_le_geomSeries (h : 0 ≤ c) : 1 ≤ geomSeries c := by simpa using geomSeries_mono le_rfl h

theorem le_geomSeries (h : 0 ≤ c) (hc : constantCoeff c = 0) : c ≤ geomSeries c := by
  rw [geomSeries_eq hc]
  exact (le_mul_of_one_le_right h (one_le_geomSeries h)).trans (le_add_of_nonneg_left zero_le_one)

/-! ## Polynomials -/

/-- The polynomials. -/
def polys : Subring Series := Polynomial.coeToPowerSeries.ringHom.range

theorem X_mem_polys : X ∈ polys := ⟨.X, Polynomial.coe_X⟩

theorem C_mem_polys (a : ℤ) : C a ∈ polys := ⟨.C a, Polynomial.coe_C a⟩

theorem truncate_mem_polys (K : ℕ) (x : Series) : truncate K x ∈ polys := ⟨trunc K x, rfl⟩

theorem truncate_eq_self (h : x ∈ polys) : ∀ᶠ K in atTop, truncate K x = x := by
  obtain ⟨p, rfl⟩ := h
  exact (eventually_gt_atTop p.natDegree).mono fun K hK => congrArg Polynomial.toPowerSeries (trunc_coe_eq_self hK)

theorem mem_polys : x ∈ polys ↔ ∀ᶠ k in atTop, coeff k x = 0 := by
  refine ⟨fun h => (truncate_eq_self h).mono fun k hk => by rw [← hk, coeff_truncate, ite_eq_right k.lt_irrefl], fun h => ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  convert truncate_mem_polys K x
  ext k
  rw [coeff_truncate, left_eq_ite_iff]
  exact fun hk => hK k (not_lt.1 hk)

theorem truncate_succ {R : Type} [CommRing R] (K : ℕ) (x : R⟦X⟧) :
    truncate (K + 1) x = truncate K x + C (coeff K x) * X ^ K := by
  simp [truncate, trunc_succ, monomial_eq_C_mul_X_pow]

theorem polys_induction {p : Series → Prop} (zero : p 0) (step : ∀ x a k, x ∈ polys → p x → p (x + C a * X ^ k))
    (h : x ∈ polys) : p x := by
  have : ∀ K, p (truncate K x) := fun K => by
    induction K with
    | zero => simpa [truncate] using zero
    | succ K ih => rw [truncate_succ]; exact step _ _ _ (truncate_mem_polys _ _) ih
  obtain ⟨K, hK⟩ := (truncate_eq_self h).exists
  exact hK ▸ this K

/-! ## Growing coefficients -/

/-- The coefficients tend to infinity. -/
def Grows (x : Series) : Prop := Tendsto (coeff · x) atTop atTop

theorem grows_iff : Grows x ↔ ∀ B : ℤ, ∀ᶠ k in atTop, B ≤ coeff k x := tendsto_atTop

theorem Grows.mono (h : Grows x) (hxy : x ≤ y) : Grows y := tendsto_atTop_mono hxy h

theorem Grows.ne_zero (h : Grows x) : x ≠ 0 :=
  let ⟨_, hk⟩ := (h.eventually_gt_atTop 0).exists; ne_zero_of_coeff_pos hk

theorem Grows.shift (h : Grows x) (n : ℕ) : Grows (X ^ n * x) :=
  (tendsto_add_atTop_iff_nat n).1 (h.congr fun k => (coeff_X_pow_mul x n k).symm)

theorem Grows.mul_left (h : Grows x) (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : y ≠ 0) : Grows (y * x) := by
  obtain ⟨n, hn⟩ := exists_X_pow_le hy h0
  exact (h.shift n).mono (mul_le_mul_of_nonneg_right hn hx)

end
end ShiftConjugacy
