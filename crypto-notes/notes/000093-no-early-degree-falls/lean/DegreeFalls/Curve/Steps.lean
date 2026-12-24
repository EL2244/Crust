import DegreeFalls.Curve.Fibres

/-!
# The equation of a step, over the power series

In the coordinate of its colour, a step of `ψₙ₊₁` from `c` to `1 / v` satisfies `vⁿ = c + c² v + … + cⁿ vⁿ⁻¹`. Lemma 6.2
rests on two facts about this equation. Forwards, it is totally ramified at the simple pole `c = 0`. Backwards, it can
be solved by a power series `c` that stays away from the simple poles of the other two colours.
-/

namespace DegreeFalls.Curve
noncomputable section
open Finset
open Polynomial hiding constantCoeff
open PowerSeries (constantCoeff)
open scoped PowerSeries LaurentSeries

variable {R K : Type} [CommRing R] [Field K] {n : ℕ} {k : Colour → ℕ} {χ χ' : Colour}

/-! ## The equation -/

/-- The equation for `v`, where a step of `ψₙ₊₁` leads from `c` to `1 / v`. -/
def stepPoly (n : ℕ) (c : R) : R[X] := X ^ n + ∑ i ∈ range n, C (c ^ (i + 1)) * X ^ i

private theorem degree_lower_terms (n : ℕ) (c : R) : (∑ i ∈ range n, C (c ^ (i + 1)) * X ^ i : R[X]).degree < n := by
  rw [sum_range]
  exact degree_sum_fin_lt _

theorem monic_stepPoly (n : ℕ) (c : R) : (stepPoly n c).Monic := monic_X_pow_add (degree_lower_terms n c)

theorem natDegree_stepPoly [Nontrivial R] (n : ℕ) (c : R) : (stepPoly n c).natDegree = n := by
  rw [stepPoly, natDegree_add_eq_left_of_degree_lt ((degree_lower_terms n c).trans_eq (degree_X_pow n).symm),
    natDegree_X_pow]

theorem coeff_stepPoly {i : ℕ} (hi : i < n) (c : R) : (stepPoly n c).coeff i = c ^ (i + 1) := by
  simp [stepPoly, -map_pow, hi, hi.ne]

theorem map_stepPoly {S : Type} [CommRing S] (f : R →+* S) (n : ℕ) (c : R) :
    (stepPoly n c).map f = stepPoly n (f c) := by
  simp [stepPoly, Polynomial.map_sum]

/-- The equation is that of the whole fibre, divided by the factor for `1 / v = c`. -/
theorem mul_eval_stepPoly [CharP R 2] (n : ℕ) (c v : R) :
    (c * v - 1) * (stepPoly n c).eval v = v ^ n * c ^ (n + 1) + (1 + v ^ (n + 1)) * c + v ^ n := by
  have : (stepPoly n c).eval v = v ^ n + c * ∑ i ∈ range n, (c * v) ^ i := by
    simp [stepPoly, eval_finsetSum, mul_sum, mul_pow, pow_succ', mul_assoc]
  rw [this]
  linear_combination c * geom_sum_mul (c * v) n - (c + v ^ n) * CharTwo.two_eq_zero (R := R)

theorem psi_inv_eq_psi_iff [CharP K 2] (hn : 1 ≤ n) {c v : K} (hc : c ≠ 0) (hv : v ≠ 0) :
    psi (n + 1) v⁻¹ = psi (n + 1) c ↔ v ^ n * c ^ (n + 1) + (1 + v ^ (n + 1)) * c + v ^ n = 0 := by
  have : v ^ n * c ^ (n + 1) + (1 + v ^ (n + 1)) * c + v ^ n = v ^ n * (c ^ (n + 1) + psi (n + 1) v⁻¹ * c + 1) := by
    rw [psi, Nat.add_sub_cancel, inv_inv, inv_pow]
    linear_combination -c * mul_inv_cancel₀ (pow_ne_zero n hv)
  rw [eq_comm, psi_eq_iff (by omega) hc, this, mul_eq_zero, or_iff_right (pow_ne_zero n hv)]

/-! ## Transcendental points avoid the poles -/

section
variable [Algebra 𝔽₂ K] {u u' : K}

theorem coord_ne_zero (hu : Transcendental 𝔽₂ u) (χ : Colour) : coord χ u ≠ 0 :=
  fun zero => (transcendental_coord_iff (χ := χ)).2 hu (zero ▸ isAlgebraic_zero)

variable [CharP K 2]

theorem one_add_coord_ne_zero (hu : Transcendental 𝔽₂ u) (χ : Colour) : 1 + coord χ u ≠ 0 :=
  fun zero => (transcendental_coord_iff (χ := χ)).2 hu (CharTwo.add_eq_zero.1 zero ▸ isAlgebraic_one)

/-- The coordinates of two colours differ by `ι`, in one direction or the other. -/
theorem coord_eq_iota (hu : Transcendental 𝔽₂ u) (ne : χ' ≠ χ) :
    coord χ u = iota (coord χ' u) ∨ coord χ' u = iota (coord χ u) := by
  have cycle : u = iota (iota (iota u)) := by
    have : 1 + (1 + u) / u = u⁻¹ := by
      rw [add_div, div_self (show u ≠ 0 from coord_ne_zero hu .x), one_div]
      linear_combination CharTwo.two_eq_zero (R := K)
    rw [iota_iota (u := u) (one_add_coord_ne_zero hu .x), iota, this, inv_inv]
  cases χ <;> cases χ' <;> simp [coord, ← cycle] at ne ⊢

/-- A step from a transcendental point satisfies the equation. -/
theorem eval_stepPoly (hk : 2 ≤ k χ) (hu : Transcendental 𝔽₂ u) (moves : u' ≠ u) (same : phi k χ u' = phi k χ u) :
    (stepPoly (k χ - 1) (coord χ u)).eval (coord χ u')⁻¹ = 0 := by
  have nonzero := coord_ne_zero (transcendental_of_phi_eq hk hu same) χ
  have fibre := (psi_inv_eq_psi_iff (n := k χ - 1) (by omega) (coord_ne_zero hu χ) (inv_ne_zero nonzero)).1
    (by rwa [inv_inv, Nat.sub_add_cancel (by omega)])
  rw [← mul_eval_stepPoly, mul_eq_zero, sub_eq_zero, mul_inv_eq_one₀ nonzero] at fibre
  exact fibre.resolve_left fun eq => moves ((coord_bijective χ).1 eq.symm)

end

/-! ## Forwards -/

/-- If `c` is prime, then Eisenstein's criterion applies to the equation. -/
theorem irreducible_stepPoly_of_prime [IsDomain R] (hn : 0 < n) {c : R} (hc : Prime c) :
    Irreducible (stepPoly n c) := by
  have prime := Ideal.isPrime_span_singleton_of_prime hc
  refine ((monic_stepPoly n c).isEisensteinAt_of_mem_of_notMem prime.ne_top (fun hi => ?_) ?_).irreducible prime
    (monic_stepPoly n c).isPrimitive (by rwa [natDegree_stepPoly])
  · simp [coeff_stepPoly (hi.trans_eq (natDegree_stepPoly n c)), Ideal.mem_span_singleton]
  · rw [coeff_stepPoly hn, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_dvd_pow_iff hc.ne_zero hc.not_isUnit]
    decide

/-- So the equation is irreducible over a field that has an unramified place at the simple pole `c = 0`. -/
theorem irreducible_stepPoly {L : Type} [Field L] (hn : 0 < n) {c : L} (h : L →+* K⸨X⸩)
    (uniformizer : h c = (PowerSeries.X : K⟦X⟧)) : Irreducible (stepPoly n c) := by
  refine (monic_stepPoly n c).irreducible_of_irreducible_map h _ ?_
  rw [map_stepPoly, uniformizer, ← LaurentSeries.coe_algebraMap, ← map_stepPoly,
    ← (monic_stepPoly n _).irreducible_iff_irreducible_map_fraction_map]
  exact irreducible_stepPoly_of_prime hn PowerSeries.X_prime

/-! ## Backwards -/

/-- In the coordinate of `χ`, the point `w` is a power series whose value is not `1`. So it stays away from `∞` and `1`,
the simple poles of the other two colours. -/
def AvoidsPoles (χ : Colour) (w : K⸨X⸩) : Prop := ∃ c : K⟦X⟧, constantCoeff c ≠ 1 ∧ coord χ w = c

variable [CharP K 2]

scoped instance : CharP K⸨X⸩ 2 := charP_of_injective_ringHom HahnSeries.C_injective 2

theorem AvoidsPoles.exists_inv [Algebra 𝔽₂ K] {w : K⸨X⸩} (h : AvoidsPoles χ' w) (hw : Transcendental 𝔽₂ w)
    (ne : χ' ≠ χ) : ∃ v : K⟦X⟧, v = (coord χ w)⁻¹ := by
  obtain ⟨c, value, hc⟩ := h
  obtain eq | eq := coord_eq_iota hw ne
  · exact ⟨1 + c, by rw [eq, iota, inv_inv, hc, map_add, map_one]⟩
  obtain ⟨d, hd⟩ : ∃ d : K⟦X⟧, (1 + c : K⸨X⸩) * d = 1 := by
    have := (1 + c).mul_inv_cancel (by simpa [CharTwo.add_eq_zero] using value.symm)
    exact ⟨(1 + c)⁻¹, by simpa using congr(($this : K⸨X⸩))⟩
  have inverse := inv_mul_cancel₀ (one_add_coord_ne_zero hw χ)
  rw [← iota, ← eq, hc] at inverse
  refine ⟨d * c, eq_inv_of_mul_eq_one_left ?_⟩
  rw [map_mul]
  linear_combination hd + (d : K⸨X⸩) * (inverse - CharTwo.add_self_eq_zero (c : K⸨X⸩))

/-- In terms of `y = A / c`, the equation `A cⁿ⁺¹ + B c + A = 0` of a fibre is monic, even where `A` vanishes. -/
private theorem monic_form {y c A : R} (h : y * c = A) (n : ℕ) (B : R) :
    c * (A ^ (n + 1) + B * y ^ n + y ^ (n + 1)) = y ^ n * (A * c ^ (n + 1) + B * c + A) := by
  rw [← h]
  ring

/-- Hensel's lemma lifts every nonzero root of the monic equation, because the derivative is `yⁿ`. -/
private theorem exists_lift (odd : Odd (n + 1)) (hn : 0 < n) (A B : K⟦X⟧) {y₀ : K} (nonzero : y₀ ≠ 0)
    (root : constantCoeff A + constantCoeff B * y₀ ^ n + y₀ ^ (n + 1) = 0) :
    ∃ y, A + B * y ^ n + y ^ (n + 1) = 0 ∧ constantCoeff y = y₀ := by
  have even : (n : K) = 0 := by simpa using natCast_eq_one_of_odd_of_two_eq_zero odd (CharTwo.two_eq_zero (R := K))
  have simple : IsUnit ((derivative (trinomial 0 n (n + 1) A B 1)).eval (.C y₀)) := by
    simp [PowerSeries.isUnit_iff_constantCoeff, trinomial, derivative_X_pow, even, nonzero]
  have hensel := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) _ (trinomial_monic hn n.lt_add_one) _
    (by simpa [trinomial, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] using root) (simple.map _)
  simpa [trinomial, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, sub_eq_zero] using hensel

variable [IsAlgClosed K]

/-- The fibre of `ψ` through `1 / v` has an unramified point `vⁿ / y` other than `1` and `1 / v`. From the multiple pole
we go to the simple one, and in any other fibre there is a choice. -/
private theorem exists_simple_root (odd : Odd (n + 1)) (hn : 2 ≤ n) (v : K) :
    ∃ y ≠ 0, v ^ n / y ≠ 1 ∧ v ^ n / y * v ≠ 1 ∧ (v ^ n) ^ (n + 1) + (1 + v ^ (n + 1)) * y ^ n + y ^ (n + 1) = 0 := by
  classical
  obtain rfl | hv := eq_or_ne v 0
  · exact ⟨1, by simp [zero_pow (show n ≠ 0 by omega), CharTwo.add_self_eq_zero]⟩
  obtain ⟨a, mem, other⟩ := exists_mem_notMem_of_card_lt_card (s := {1, v⁻¹}) (t := psiFibre (n + 1) (psi (n + 1) v⁻¹))
    (by rw [card_psiFibre odd (by omega)]; exact card_le_two.trans_lt (by omega))
  rw [mem_psiFibre (by omega)] at mem
  rw [mem_insert, mem_singleton, not_or] at other
  have ha : a ≠ 0 := by rintro rfl; simp at mem
  have root := (psi_inv_eq_psi_iff (by omega) ha hv).1 ((psi_eq_iff (by omega) ha).2 mem).symm
  refine ⟨v ^ n / a, div_ne_zero (pow_ne_zero n hv) ha, ?_⟩
  rw [div_div_cancel₀ (pow_ne_zero n hv)]
  exact ⟨other.1, mt eq_inv_of_mul_eq_one_left other.2,
    by simpa [root, ha] using monic_form (div_mul_cancel₀ (v ^ n) ha) n (1 + v ^ (n + 1))⟩

/-- By Hensel's lemma, that point moves with `v` as a power series. -/
theorem exists_series_root (odd : Odd (n + 1)) (hn : 2 ≤ n) (v : K⟦X⟧) :
    ∃ c : K⟦X⟧, constantCoeff c ≠ 1 ∧ c * v ≠ 1 ∧ v ^ n * c ^ (n + 1) + (1 + v ^ (n + 1)) * c + v ^ n = 0 := by
  obtain ⟨y₀, nonzero, ne_one, moves, root⟩ := exists_simple_root odd hn (constantCoeff v)
  obtain ⟨y, lifted, rfl⟩ :=
    exists_lift odd (by omega) ((v ^ n) ^ (n + 1)) (1 + v ^ (n + 1)) nonzero (by simpa using root)
  have value : constantCoeff (v ^ n * y⁻¹) = constantCoeff v ^ n / constantCoeff y := by simp [div_eq_mul_inv]
  have product : y * (v ^ n * y⁻¹) = v ^ n := by rw [mul_left_comm, y.mul_inv_cancel nonzero, mul_one]
  refine ⟨v ^ n * y⁻¹, value ▸ ne_one, fun h => moves (by rw [← value, ← map_mul, h, map_one]), ?_⟩
  simpa [lifted, ne_zero_of_map nonzero] using monic_form product n (1 + v ^ (n + 1))

/-- **Walking backwards.** A point that is to be left by the colour `χ'` can be reached by any other colour. -/
theorem AvoidsPoles.exists_step_back [Algebra 𝔽₂ K] (odd : Odd (k χ)) (hk : 3 ≤ k χ) {w' : K⸨X⸩}
    (h : AvoidsPoles χ' w') (hw : Transcendental 𝔽₂ w') (ne : χ' ≠ χ) :
    ∃ w, AvoidsPoles χ w ∧ w' ≠ w ∧ phi k χ w' = phi k χ w := by
  obtain ⟨n, hn⟩ : ∃ n, k χ = n + 1 := ⟨k χ - 1, by omega⟩
  obtain ⟨v, hv⟩ := h.exists_inv hw ne
  obtain ⟨c, value, moves, root⟩ := exists_series_root (hn ▸ odd) (by omega) v
  obtain ⟨w, hc⟩ := (coord_bijective χ).2 (c : K⸨X⸩)
  have nonzero := coord_ne_zero hw χ
  refine ⟨w, ⟨c, value, hc⟩, fun eq => moves (HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_), ?_⟩
  · rw [map_mul, hv, ← hc, ← eq, mul_inv_cancel₀ nonzero, map_one]
  replace root := congr(($root : K⸨X⸩))
  simp only [map_add, map_mul, map_pow, map_one, map_zero, hv, ← hc] at root
  have := (psi_inv_eq_psi_iff (by omega) (fun zero => by simp [zero, nonzero] at root) (inv_ne_zero nonzero)).2 root
  rwa [inv_inv, ← hn] at this

end
end DegreeFalls.Curve
