import GroupDiameter.Fourier
import Shared.Algebra.Representations.Young.Tuples

/-! # Mixing as a trace (Section 4)

The total collision probability `a_ℓ(μ)` is the expected number of `ℓ`-tuples that `g⁻¹ g'` fixes. This is the trace of
a positive semidefinite matrix, from which Lemma 4.1 follows. The paper's `ρ_ℓ` is `tuples n ℓ`, and its `φ_λ` is
`specht n Y` for a Young diagram `Y`. -/

noncomputable section

open Equiv Finset Matrix UnitaryRep YoungDiagram

namespace GroupDiameter

variable {n ℓ t : ℕ} {μ μ₁ μ₂ ν : Law (Perm (Fin n))}

/-- The paper's `T_ℓ(ν)`: the expected number of `ℓ`-tuples that a sample from `ν` fixes. -/
def fixedTuples (ℓ : ℕ) (ν : Law (Perm (Fin n))) : ℝ := ν.ex fun σ => #{x : Tuple n ℓ | σ • x = x}

theorem fixedTuples_nonneg : 0 ≤ fixedTuples ℓ ν := ν.ex_nonneg _ fun _ => Nat.cast_nonneg _

theorem fixedTuples_eq_tr : fixedTuples ℓ ν = tr (tuples n ℓ) ν := by
  simp [tr_eq_ex, character_ofMulAction, fixedTuples]

theorem collisions_eq_frobeniusNorm_sq : collisions ℓ μ = (transform (tuples n ℓ) μ).frobeniusNorm ^ 2 := by
  have entry (y x) : transform (tuples n ℓ) μ y x = (μ.pr fun g => g • x = y : ℝ) := by
    simp [transform_apply, Matrix.sum_apply, ofMulAction_apply, μ.pr_eq_sum, sum_filter, eq_comm,
      apply_ite Complex.ofReal]
  rw [frobeniusNorm_sq, sum_comm]
  simp [collisions, entry]

/-- Equation (4): `a_ℓ(μ) = T_ℓ(μ̃)`. -/
theorem collisions_eq_fixedTuples : collisions ℓ μ = fixedTuples ℓ (symmetrize μ) := by
  rw [collisions_eq_frobeniusNorm_sq, fixedTuples_eq_tr, tr, transform_symmetrize]
  exact frobeniusNorm_sq_eq_re_trace _

/-- A trace is the sum of the traces on the irreducible constituents. -/
theorem tr_eq_sum_specht {m : Type} [Fintype m] [DecidableEq m] (φ : UnitaryRep (Perm (Fin n)) m) :
    tr φ ν = ∑ Y ∈ ofCard n, multiplicity (specht n Y) φ * tr (specht n Y) ν := by
  refine (congrArg Complex.re (trace_fourier_eq_sum_specht φ fun g => ν.mass g)).trans ?_
  rw [Complex.re_sum]
  exact sum_congr rfl fun Y _ => by rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]; rfl

/-! ## Lemma 4.1 -/

/-- **Lemma 4.1(a).** The trace grows with the length of the tuples, because every multiplicity does. -/
theorem PositiveDefinite.fixedTuples_mono (hν : PositiveDefinite ν) (h : t ≤ ℓ) (hℓ : ℓ ≤ n) :
    fixedTuples t ν ≤ fixedTuples ℓ ν := by
  rw [fixedTuples_eq_tr, fixedTuples_eq_tr, tr_eq_sum_specht (tuples n t), tr_eq_sum_specht (tuples n ℓ)]
  refine sum_le_sum fun Y hY => mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (hν.tr_nonneg _)
  rw [multiplicity_specht_tuples (mem_ofCard.1 hY) (h.trans hℓ), multiplicity_specht_tuples (mem_ofCard.1 hY) hℓ]
  refine Finset.card_le_card fun T hT => ?_
  simp only [mem_filter, mem_univ, true_and] at hT ⊢
  exact ⟨hT.1, fun i hi => hT.2 i (by omega)⟩

theorem collisions_mono (h : t ≤ ℓ) (hℓ : ℓ ≤ n) : collisions t μ ≤ collisions ℓ μ := by
  simpa only [collisions_eq_fixedTuples] using (positiveDefinite_symmetrize μ).fixedTuples_mono h hℓ

/-- **Lemma 4.1(b).** Further steps, before or after, never spoil mixing. -/
theorem collisions_mul_le_min : collisions ℓ (μ₁ * μ₂) ≤ min (collisions ℓ μ₁) (collisions ℓ μ₂) := by
  simp only [collisions_eq_frobeniusNorm_sq, map_mul]
  refine le_min (pow_le_pow_left₀ (frobeniusNorm_nonneg _) ?_ 2) (pow_le_pow_left₀ (frobeniusNorm_nonneg _) ?_ 2)
  · exact (frobeniusNorm_mul_le_mul_opNorm _ _).trans
      (mul_le_of_le_one_right (frobeniusNorm_nonneg _) (opNorm_transform_le _ _))
  · exact (frobeniusNorm_mul_le_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (frobeniusNorm_nonneg _) (opNorm_transform_le _ _))

/-- **Lemma 4.1(c).** A convolution mixes as well as if the eigenvalues of one of its factors were squared. -/
theorem collisions_mul_le_fixedTuples_sq (ℓ : ℕ) (μ₁ μ₂ : Law (Perm (Fin n))) :
    ∃ μ ∈ [μ₁, μ₂], collisions ℓ (μ₁ * μ₂) ≤ fixedTuples ℓ (symmetrize μ ^ 2) := by
  simpa only [collisions_eq_frobeniusNorm_sq, fixedTuples_eq_tr, Nat.cast_ofNat, schattenNorm_two, List.prod_cons,
    List.prod_nil, mul_one] using holder (tuples n ℓ) (μs := [μ₁, μ₂]) 2 (k := 2) two_ne_zero rfl

theorem Mixes.mono (h : Mixes μ ℓ) (ht : t ≤ ℓ) : Mixes μ t :=
  ⟨ht.trans h.le, (collisions_mono ht h.le).trans h.collisions_le⟩

theorem Mixes.mul_right (h : Mixes μ₁ t) (μ₂ : Law (Perm (Fin n))) : Mixes (μ₁ * μ₂) t :=
  ⟨h.le, (le_min_iff.1 collisions_mul_le_min).1.trans h.collisions_le⟩

theorem Mixes.fixedTuples_le (h : Mixes μ t) : fixedTuples t (symmetrize μ) ≤ 2 :=
  collisions_eq_fixedTuples.ge.trans h.collisions_le

end GroupDiameter
