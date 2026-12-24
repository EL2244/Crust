import DegreeFalls.Curve.Interpolation.Covers
import DegreeFalls.Curve.Maps

/-!
# The fibres of the three maps (Section 6.1)

The fibre of `ψⱼ` over `t` consists of the roots of `cʲ + t c + 1`, and these are distinct if `j` is odd. So the map of
each colour is a cover of the stated degree. It takes transcendental values exactly at the transcendental points.
-/

namespace DegreeFalls.Curve
noncomputable section
open Finset Function Polynomial

variable {K : Type} [Field K] {j : ℕ} {k : Colour → ℕ} {χ : Colour} {u c t : K}

/-! ## The coordinates -/

theorem iota_bijective : Bijective (iota : K → K) := inv_involutive.bijective.comp (AddGroup.addLeft_bijective 1)

theorem coord_bijective (χ : Colour) : Bijective (coord χ : K → K) := by
  cases χ
  exacts [bijective_id, iota_bijective, iota_bijective.comp iota_bijective]

/-- The numerator of `coord χ u`. -/
def top : Colour → K → K
  | .x, u => u
  | .y, _ => 1
  | .z, u => 1 + u

/-- The denominator of `coord χ u`. -/
def bottom : Colour → K → K
  | .x, _ => 1
  | .y, u => 1 + u
  | .z, u => u

theorem degreeLE_top (χ : Colour) : DegreeLE 1 (top χ : K → K) := by
  cases χ
  exacts [degreeLE_id, .const 1, .add (.const 1) degreeLE_id]

theorem degreeLE_bottom (χ : Colour) : DegreeLE 1 (bottom χ : K → K) := by
  cases χ
  exacts [.const 1, .add (.const 1) degreeLE_id, degreeLE_id]

/-! ## The map `ψ` -/

theorem psi_zero (hj : 2 ≤ j) : psi j (0 : K) = 0 := by
  rw [psi, zero_pow (by omega), inv_zero, add_zero]

theorem psi_div (hj : 2 ≤ j) (a b : K) : psi j (a / b) = (a ^ j + b ^ j) / (a * b ^ (j - 1)) := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [psi_zero hj]
  obtain rfl | hb := eq_or_ne b 0
  · simp [psi_zero hj, zero_pow (show j - 1 ≠ 0 by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [psi, Nat.add_sub_cancel, div_pow, inv_div, div_add_div _ _ (pow_ne_zero _ hb) ha, pow_succ, pow_succ, mul_comm a]

open Classical in
/-- The fibre of `ψⱼ` over `t`, as the set of roots of `1 + t X + Xʲ`. -/
def psiFibre (j : ℕ) (t : K) : Finset K := (trinomial 0 1 j 1 t 1).roots.toFinset

theorem mem_psiFibre (hj : 2 ≤ j) : c ∈ psiFibre j t ↔ c ^ j + t * c + 1 = 0 := by
  classical
  rw [psiFibre, Multiset.mem_toFinset, mem_roots (trinomial_monic one_pos hj).ne_zero]
  simp [trinomial, add_comm, add_left_comm]

theorem card_psiFibre_le (hj : 2 ≤ j) (t : K) : #(psiFibre j t) ≤ j := by
  classical
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (trinomial_natDegree one_pos hj one_ne_zero))

variable [CharP K 2]

theorem psi_eq_iff (hj : 2 ≤ j) (hc : c ≠ 0) : psi j c = t ↔ c ^ j + t * c + 1 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have : c ^ (n + 1) + t * c + 1 = (psi (n + 1) c + t) * c := by
    rw [psi, Nat.add_sub_cancel]
    linear_combination -inv_mul_cancel₀ hc
  rw [this, mul_eq_zero, or_iff_left hc, CharTwo.add_eq_zero]

/-- The map `ψⱼ` is unramified away from its poles. -/
theorem card_psiFibre [IsAlgClosed K] (odd : Odd j) (hj : 2 ≤ j) (t : K) : #(psiFibre j t) = j := by
  classical
  have separable : (trinomial 0 1 j 1 t 1).Separable := by
    have : derivative (trinomial 0 1 j 1 t 1) = C t + X ^ (j - 1) := by
      simp [trinomial, derivative_X_pow, natCast_eq_one_of_odd_of_two_eq_zero odd (CharTwo.two_eq_zero (R := K))]
    refine ⟨1, -X, ?_⟩
    rw [this, trinomial, C_1]
    linear_combination -mul_pow_sub_one odd.pos.ne' (X : K[X])
  rw [psiFibre, Multiset.toFinset_card_of_nodup (nodup_roots separable), IsAlgClosed.card_roots_eq_natDegree,
    trinomial_natDegree one_pos hj one_ne_zero]

/-! ## The three covers -/

theorem iota_iota (h : 1 + u ≠ 0) : iota (iota u) = (1 + u) / u := by
  have : 1 + (1 + u)⁻¹ = u / (1 + u) := by
    rw [eq_div_iff h]
    linear_combination inv_mul_cancel₀ h + CharTwo.two_eq_zero (R := K)
  rw [iota, iota, this, inv_div]

theorem phi_eq_psi_div (hk : 2 ≤ k χ) (u : K) : phi k χ u = psi (k χ) (top χ u / bottom χ u) := by
  cases χ
  · simp [phi, coord, top, bottom]
  · simp [phi, coord, iota, top, bottom]
  by_cases h : 1 + u = 0
  · -- This is a pole, where both sides have the value `0` by convention.
    rw [top, h, zero_div, psi_zero hk]
    simp [phi, psi, coord, iota, h, CharTwo.add_self_eq_zero]
  · exact congrArg (psi _) (iota_iota h)

theorem phi_eq_iff (hk : 2 ≤ k χ) (ht : t ≠ 0) : phi k χ u = t ↔ coord χ u ∈ psiFibre (k χ) t := by
  rw [mem_psiFibre hk, phi]
  by_cases h : coord χ u = 0
  · simp [h, psi_zero hk, ht.symm, zero_pow (show k χ ≠ 0 by omega)]
  · exact psi_eq_iff hk h

/-- The map of the colour `χ`, as a cover of degree `k χ`. -/
def cover [IsAlgClosed K] (odd : Odd (k χ)) (hk : 2 ≤ k χ) : Cover K where
  toFun := phi k χ
  degree := k χ
  num u := top χ u ^ k χ + bottom χ u ^ k χ
  den u := top χ u * bottom χ u ^ (k χ - 1)
  fibre t := (psiFibre (k χ) t).map (Equiv.ofBijective _ (coord_bijective χ)).symm.toEmbedding
  degree_pos := by omega
  degree_num := ((degreeLE_top χ).pow_of_linear le_rfl).add ((degreeLE_bottom χ).pow_of_linear le_rfl)
  degree_den := ((degreeLE_top χ).mul ((degreeLE_bottom χ).pow_of_linear le_rfl)).mono (by omega)
  eq_div u := by rw [phi_eq_psi_div hk, psi_div hk]
  mem_fibre ht := mem_map_equiv.trans (phi_eq_iff hk ht).symm
  card_fibre _ := by rw [card_map, card_psiFibre odd hk]

/-! ## Transcendental points -/

variable [Algebra 𝔽₂ K]

omit [CharP K 2] in
theorem transcendental_coord_iff : Transcendental 𝔽₂ (coord χ u) ↔ Transcendental 𝔽₂ u := by
  cases χ <;> simp [Transcendental, ← mem_algebraicClosure_iff, coord, iota, add_mem_cancel_left]

theorem isAlgebraic_psi_iff (hj : 2 ≤ j) : IsAlgebraic 𝔽₂ (psi j c) ↔ IsAlgebraic 𝔽₂ c := by
  refine ⟨fun h => ?_, fun h => (h.pow _).add h.inv⟩
  obtain rfl | hc := eq_or_ne c 0
  · exact isAlgebraic_zero
  refine IsAlgebraic.restrictScalars 𝔽₂ (S := algebraicClosure 𝔽₂ K)
    ⟨trinomial 0 1 j 1 ⟨psi j c, h.isIntegral⟩ 1, (trinomial_monic one_pos hj).ne_zero, ?_⟩
  simpa [trinomial, add_comm, add_left_comm] using (psi_eq_iff hj hc).1 rfl

theorem transcendental_phi_iff (hk : 2 ≤ k χ) : Transcendental 𝔽₂ (phi k χ u) ↔ Transcendental 𝔽₂ u :=
  (isAlgebraic_psi_iff hk).not.trans transcendental_coord_iff

/-- A step from a transcendental point leads to a transcendental point. -/
theorem transcendental_of_phi_eq (hk : 2 ≤ k χ) {u' : K} (hu : Transcendental 𝔽₂ u) (eq : phi k χ u' = phi k χ u) :
    Transcendental 𝔽₂ u' := by
  rwa [← transcendental_phi_iff hk, eq, transcendental_phi_iff hk]

omit [CharP K 2] in
/-- The powers of one transcendental element are infinitely many others. -/
theorem infinite_transcendental [h : Algebra.Transcendental 𝔽₂ K] : {a : K | Transcendental 𝔽₂ a}.Infinite := by
  obtain ⟨t, ht⟩ := h
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => t ^ (n + 1)) (fun i j eq => ?_) (ht.pow ·.succ_pos)
  have : (X ^ (i + 1) : 𝔽₂[X]) = X ^ (j + 1) := transcendental_iff_injective.1 ht (by simpa using eq)
  simpa using congrArg natDegree this

end
end DegreeFalls.Curve
