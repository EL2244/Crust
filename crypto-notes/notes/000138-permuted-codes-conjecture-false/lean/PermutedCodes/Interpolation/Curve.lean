import PermutedCodes.Interpolation.Hasse
import PermutedCodes.FunctionField.Degree

/-!
# Vanishing along the curve (Lemma 6.4)

Stack `T` words of an AG code, the values of functions `f t ∈ L(G)`. Each column is a point of one curve. Along that curve,
a derivative of order `k` of a polynomial of degree `τ` becomes a function with at most `(τ - k) deg G` poles. Each column
at which the polynomial vanishes to order `m` gives that function `m - k` zeros. If these outnumber its poles, the function
is zero, and the derivative vanishes at every column.
-/

noncomputable section

namespace PermutedCodes

open Finset MvPolynomial

variable {K : Type} [Field K] {N T τ m j : ℕ} {Ψ : MvPolynomial (Fin T) K} {β : Fin T → ℕ}

section Along

variable {F : Type} [Field F] [Algebra K F] {f : Fin T → F} {a : Fin T → K} {P : Place K F}

/-- The function `Ψ⁽ᵝ⁾(f₁, …, f_T)`. -/
def along (f : Fin T → F) (β : Fin T → ℕ) (Ψ : MvPolynomial (Fin T) K) : F := hasse β f (map (algebraMap K F) Ψ)

theorem along_eq_sum :
    along f β Ψ = ∑ s ∈ Ψ.support, Ψ.coeff s • ∏ t, f t ^ (s t - β t) * algebraMap K F ((s t).choose (β t)) := by
  rw [along, hasse_eq_sum]
  exact sum_congr (Finset.ext fun s => by simp [coeff_map]) fun s _ => by simp [coeff_map, Algebra.smul_def]

theorem along_taylor (a : Fin T → K) : along (fun t => f t - algebraMap K F (a t)) β (taylor a Ψ) = along f β Ψ := by
  have : map (algebraMap K F) (taylor a Ψ) = taylor (fun t => algebraMap K F (a t)) (map (algebraMap K F) Ψ) := by
    induction Ψ using MvPolynomial.induction_on <;> simp [*]
  rw [along, this, hasse_taylor, along]
  congr 2
  exact _root_.funext fun t => sub_add_cancel _ _

theorem hasValue_along (hf : ∀ t, P.HasValue (f t) (a t)) : P.HasValue (along f β Ψ) (hasse β a Ψ) := by
  rw [along_eq_sum, hasse_eq_sum]
  refine .sum fun s _ => .smul ?_ _
  induction (univ : Finset (Fin T)) using Finset.cons_induction with
  | empty => simpa using P.hasValue_const 1
  | cons t _ _ ih => simpa only [prod_cons] using (((hf t).pow _).mul (P.hasValue_const _)).mul ih

/-- A monomial of degree `d` contributes a product of `d - |β|` of the functions. -/
theorem along_mem_atLeast {n k : ℤ} (hf : ∀ t, f t ∈ P.atLeast n)
    (h : ∀ s ∈ Ψ.support, k ≤ ((∑ t, s t : ℕ) - (∑ t, β t : ℕ)) * n) : along f β Ψ ∈ P.atLeast k := by
  rw [along_eq_sum]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ <|
    Place.mem_of_le (Place.prod_mem (n := fun t => (s t - β t) * n) fun t _ => ?_) (by simpa [← sum_mul] using h s hs)
  obtain lt | le := lt_or_ge (s t) (β t)
  · simp [Nat.choose_eq_zero_of_lt lt]
  · exact Place.mem_of_le (Place.mul_mem (Place.pow_mem (hf t) _) (P.const_mem _)) (by simp [le])

/-- The poles of the function are bounded by `(τ - |β|) G`. -/
theorem along_poles {G : Divisor K F} (hf : ∀ t, f t ∈ riemannRoch G)
    (hΨ : 0 ≤ G ∧ Ψ ∈ polys K T τ ∨ Ψ ∈ forms K T τ) (P : Place K F) :
    along f β Ψ ∈ P.atLeast ((τ - (∑ t, β t : ℕ)) * -G P) := by
  refine along_mem_atLeast (fun t => mem_riemannRoch.1 (hf t) P) fun s hs => ?_
  obtain ⟨effective, hΨ⟩ | hΨ := hΨ
  · have := (sum_le_totalDegree hs).trans ((mem_restrictTotalDegree ..).1 hΨ)
    exact mul_le_mul_of_nonpos_right (by omega) (neg_nonpos.2 (effective P))
  · rw [← isHomogeneous_iff.1 ((mem_homogeneousSubmodule τ Ψ).1 hΨ) s hs, Finsupp.sum_id_eq_sum]

/-- A point of multiplicity `m` gives the function a zero of order `m - |β|`. -/
theorem along_zero (hf : ∀ t, P.HasValue (f t) (a t)) (h : Ψ.VanishesToOrder a m) :
    along f β Ψ ∈ P.atLeast (m - (∑ t, β t : ℕ)) := by
  rw [← along_taylor a]
  exact along_mem_atLeast hf fun s hs => by have := Finsupp.sum_id_eq_sum s ▸ h s hs; omega

end Along

/-- **Lemma 6.4.** A polynomial that vanishes to order `m` at enough columns vanishes to order `j` at all of them. -/
theorem Curve.vanishes_along (X : Curve K N) {c : Fin T → Fin N → K} (hc : ∀ t, c t ∈ X.code)
    (hΨ : 0 ≤ X.G ∧ Ψ ∈ polys K T τ ∨ Ψ ∈ forms K T τ) (S : Finset (Fin N))
    (zeros : ∀ i ∈ S, Ψ.VanishesToOrder (fun t => c t i) m)
    (enough : ∀ k < j, k ≤ τ → ((τ : ℤ) - k) * deg X.G < ((m : ℤ) - k) * #S) (i : Fin N) :
    Ψ.VanishesToOrder (fun t => c t i) j := by
  classical
  choose f hf value using hc
  refine vanishesToOrder_iff.2 fun β hβ => ?_
  obtain high | low := lt_or_ge τ (∑ t, β t)
  · exact hasse_eq_zero_of_lt (hΨ.elim (·.2) fun h => (forms_eq (K := K) ▸ h).1) high
  suffices along f β Ψ = 0 from (hasValue_along fun t => value t i).unique (by simpa [this] using (X.P i).hasValue_const 0)
  have poles := along_poles (β := β) hf hΨ
  have roots (i) (hi : i ∈ S) := along_zero (β := β) (fun t => value t i) (zeros i hi)
  generalize ∑ t, β t = k at *
  refine eq_zero_of_deg_neg (G := ((τ : ℤ) - k) • X.G - ∑ i ∈ S, Finsupp.single (X.P i) ((m : ℤ) - k))
    (mem_riemannRoch.2 fun P => ?_) ?_
  · by_cases hP : ∃ i ∈ S, X.P i = P
    · obtain ⟨i, hi, rfl⟩ := hP
      simpa [Finsupp.single_apply, X.distinct.eq_iff, hi, X.disjoint] using roots i hi
    · have away (n : ℤ) : ∑ i ∈ S, Finsupp.single (X.P i) n P = 0 :=
        sum_eq_zero fun i hi => Finsupp.single_eq_of_ne' fun h => hP ⟨i, hi, h⟩
      simpa [away] using poles P
  · simp only [map_sub, map_zsmul, smul_eq_mul, map_sum, deg_single, X.rational, sum_const, nsmul_eq_mul, Nat.cast_one]
    linarith [enough k hβ low]

/-- If `G ≥ 0`, one inequality is enough. -/
theorem Curve.vanishes_along_of_effective (X : Curve K N) (effective : 0 ≤ X.G) {c : Fin T → Fin N → K}
    (hc : ∀ t, c t ∈ X.code) (hΨ : Ψ ∈ polys K T τ) (S : Finset (Fin N))
    (zeros : ∀ i ∈ S, Ψ.VanishesToOrder (fun t => c t i) m) (enough : τ * deg X.G < ((m : ℤ) - j + 1) * #S) (i : Fin N) :
    Ψ.VanishesToOrder (fun t => c t i) j := by
  refine X.vanishes_along hc (.inl ⟨effective, hΨ⟩) S zeros (fun k hk _ => ?_) i
  calc ((τ : ℤ) - k) * deg X.G ≤ τ * deg X.G := mul_le_mul_of_nonneg_right (by omega) (deg_nonneg effective)
    _ < ((m : ℤ) - j + 1) * #S := enough
    _ ≤ ((m : ℤ) - k) * #S := mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)

/-- A member of `W` that vanishes to order `m` at `n` of the columns of `c` vanishes to order `j` at all of them. This is all
that a test needs in order to accept the words `c t` in disguise. -/
def Forces (W : Submodule K (MvPolynomial (Fin T) K)) (m j : ℕ) (c : Fin T → Fin N → K) (n : ℝ) : Prop :=
  ∀ Ψ ∈ W, ∀ S : Finset (Fin N), n ≤ #S → (∀ i ∈ S, Ψ.VanishesToOrder (fun t => c t i) m) →
    ∀ i, Ψ.VanishesToOrder (fun t => c t i) j

end PermutedCodes
