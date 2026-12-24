import ShamirLeakage.Inverse.Directions

/-!
# Pairs, and the relations that they differentiate to (Section 16.4)

If a function correlates with the phases of `R` and of `R - S`, we expect its derivative in the direction `y` to
correlate with the phase of `R(X + y) - R(X) + S(X)`. A pair is a choice of `R` and `S` at every party, such that these
polynomials form a relation for every direction.
-/

noncomputable section

namespace ShamirLeakage.Inverse

open Finset Polynomial ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {Z h : (ZMod p)[X]} {d k ν : ℕ}

/-- The function `ψ` with the phase of `R` divided out. -/
def twist (ψ : ZMod p → ℂ) (R : (ZMod p)[X]) (x : ZMod p) : ℂ := ψ x * e (-R.eval x)

theorem fourier_twist (ψ : ZMod p → ℂ) (R : (ZMod p)[X]) (ξ : ZMod p) :
    fourier (twist ψ R) ξ = corr ψ (R + monomial 1 ξ) := by
  simp only [fourier_eq_mean, twist, corr_eq_mean, eval_add, eval_monomial, pow_one, neg_add, map_add_eq_mul,
    mul_assoc]

/-- Tuples `R` and `S` that satisfy the paper's **condition (16.6)**, with a modulus of degree at most `ν`. -/
structure Pair (I : Finset (ZMod p)) (Z : (ZMod p)[X]) (d k ν : ℕ) where
  R : ZMod p → (ZMod p)[X]
  S : ZMod p → (ZMod p)[X]
  modulus : (ZMod p)[X]
  isPhase_R : ∀ z, IsPhase (d + 1) (R z)
  isPhase_S : ∀ z, IsPhase d (S z)
  no_linear_term : ∀ z, (R z).coeff 1 = 0
  modulus_ne_zero : modulus ≠ 0
  modulus_le : modulus.natDegree ≤ ν
  orthogonal_R : ∀ j, Orthogonal I (fun z => (R z).coeff j) (Z * modulus) (j * k - ν)
  orthogonal_S : ∀ j, Orthogonal I (fun z => (S z).coeff j) modulus (j * k - ν)

namespace Pair

variable (P : Pair I Z d k ν)

/-- The same pair, with a weaker bound. -/
def weaken {ν' : ℕ} (le : ν ≤ ν') : Pair I Z d k ν' :=
  { P with
    modulus_le := P.modulus_le.trans le
    orthogonal_R j := (P.orthogonal_R j).mono dvd_rfl (by omega)
    orthogonal_S j := (P.orthogonal_S j).mono dvd_rfl (by omega) }

/-- The entry of the paper's `Δ_h(R, S)` at a party `z` whose direction is `y`. -/
def delta (z y : ZMod p) : (ZMod p)[X] := taylor y (P.R z) - P.R z - C ((P.R z).eval y) + P.S z

theorem eval_delta (z y x : ZMod p) :
    (P.delta z y).eval x = (P.R z).eval (x + y) - (P.R z - P.S z).eval x - (P.R z).eval y := by
  simp only [delta, eval_add, eval_sub, taylor_eval, eval_C]
  ring

theorem isPhase_delta (z y : ZMod p) : IsPhase d (P.delta z y) :=
  .add ⟨natDegree_sub_C.trans_le (natDegree_taylor_sub (P.isPhase_R z).1 y),
    by simp [taylor_coeff_zero, (P.isPhase_R z).2]⟩ (P.isPhase_S z)

/-- **Lemma 16.2.** In every direction, a pair differentiates to a relation. -/
theorem orthogonal_delta (setting : Setting I Z d k) (hν : ν ≤ k) (hh : h ∈ (directions Z k).support) (j : ℕ) :
    Orthogonal I (fun z => (P.delta z (h.eval z)).coeff j) P.modulus (j * k - ν) := by
  obtain rfl | pos := j.eq_zero_or_pos
  · exact Orthogonal.zero.congr fun z _ _ => (P.isPhase_delta z _).2
  have higher (l : ℕ) :
      Orthogonal I (fun z => (P.R z).coeff (l + 1 + j) * (h ^ (l + 1)).eval z) P.modulus (j * k - ν) := by
    have := natDegree_pow_le_of_le (l + 1) (natDegree_le_of_mem_degreeLT (setting.mem_degreeLT hh))
    have := Nat.le_mul_of_pos_left k pos
    exact (P.orthogonal_R _).mul_eval (mul_dvd_mul_right (dvd_pow (dvd_of_mem_randomMultiple hh) l.succ_ne_zero) _)
      (by rw [add_mul _ j]; omega)
  refine ((Orthogonal.sum (J := range (d + 1)) fun l _ => (higher l).const_mul ((l + 1 + j).choose j)).add
    (P.orthogonal_S j)).congr fun z _ _ => ?_
  have deg : (hasseDeriv j (P.R z)).natDegree < d + 1 + 1 :=
    (natDegree_hasseDeriv_le _ j).trans_lt (by have := (P.isPhase_R z).1; omega)
  simp only [delta, coeff_add, coeff_sub, taylor_coeff, coeff_C, ite_eq_right pos.ne']
  rw [eval_eq_sum_range' deg, sum_range_succ']
  simp [hasseDeriv_coeff, mul_assoc]

/-- The paper's `w_i`: as a function of the direction, the correlation of the derivative with the expected phase. -/
def response (ψ : ZMod p → ZMod p → ℂ) (z : ZMod p) : ZMod p → ℂ :=
  crossCorr (twist (ψ z) (P.R z)) (twist (ψ z) (P.R z - P.S z))

variable {ψ : ZMod p → ZMod p → ℂ}

/-- **Identity (16.9).** Dividing out the two phases removes `Δ` from the phase of the derivative. -/
theorem corr_derivatives (z : ZMod p) (W : (ZMod p)[X]) : corr (derivatives ψ h z) W =
    corr (fun x => twist (ψ z) (P.R z) (x + h.eval z) * conj (twist (ψ z) (P.R z - P.S z) x))
      (W - P.delta z (h.eval z)) * e ((P.R z).eval (h.eval z)) := by
  simp only [corr_eq_mean, ← cex_mul_const, derivatives, twist, map_mul, ← map_neg_eq_conj]
  refine mean_congr fun x _ => ?_
  rw [mul_mul_mul_comm, mul_assoc _ _ (e (-(W - _).eval x)), mul_assoc _ _ (e ((P.R z).eval _))]
  simp only [← map_add_eq_mul, eval_sub W, eval_delta]
  congr 2
  ring

theorem corr_delta (z : ZMod p) :
    corr (derivatives ψ h z) (P.delta z (h.eval z)) = P.response ψ z (h.eval z) * e ((P.R z).eval (h.eval z)) := by
  rw [P.corr_derivatives]
  simp only [corr_eq_mean, response, crossCorr, sub_self, eval_zero, neg_zero, map_zero_eq_one, mul_one]

variable (hψ : ∀ z x, ‖ψ z x‖ ≤ 1)
include hψ

theorem sum_fourier_response_le (z : ZMod p) : ∑ ξ, ‖fourier (P.response ψ z) ξ‖ ≤ 1 :=
  sum_fourier_crossCorr_le_one (by simpa [twist] using hψ z) (by simpa [twist] using hψ z)

/-- **Identity (16.10).** A large Fourier coefficient of the response supplies the missing linear term. -/
theorem fourier_response_le (z ξ : ZMod p) :
    ‖fourier (P.response ψ z) ξ‖ ≤ ‖corr (ψ z) (P.R z + monomial 1 ξ)‖ ∧
      ‖fourier (P.response ψ z) ξ‖ ≤ ‖corr (ψ z) (P.R z - P.S z + monomial 1 ξ)‖ := by
  rw [response, fourier_crossCorr, norm_mul, Complex.norm_conj, fourier_twist, fourier_twist]
  exact ⟨mul_le_of_le_one_right (norm_nonneg _) (norm_corr_le (hψ z) _),
    mul_le_of_le_one_left (norm_nonneg _) (norm_corr_le (hψ z) _)⟩

end Pair

/-- The relation `Δ_h(R, S)`, for a direction `h`. -/
def Setting.relation (setting : Setting I Z d k) (P : Pair I Z d k (k / 200)) (h : (ZMod p)[X]) : Relation I d k :=
  if hh : h ∈ (directions Z k).support then
    { poly z := P.delta z (h.eval z)
      modulus := P.modulus
      isPhase z := P.isPhase_delta z _
      modulus_ne_zero := P.modulus_ne_zero
      modulus_le := P.modulus_le.trans (by omega)
      orthogonal j := (P.orthogonal_delta setting (Nat.div_le_self _ _) hh j).mono dvd_rfl (by omega) }
  else .trivial I d k

variable (setting : Setting I Z d k) (P : Pair I Z d k (k / 200)) (hh : h ∈ (directions Z k).support)
include hh

theorem Setting.relation_poly (z : ZMod p) : (setting.relation P h).poly z = P.delta z (h.eval z) := by
  rw [Setting.relation, dite_eq_left hh]

theorem Setting.relation_modulus : (setting.relation P h).modulus = P.modulus := by rw [Setting.relation, dite_eq_left hh]

end ShamirLeakage.Inverse
