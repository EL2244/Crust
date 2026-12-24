import GowersFour.Correlation.Norms
import Shared.Algebra.MvPolynomial.Differences
/-!
# The easy direction

These are the remarks of the introduction, and they also test the definitions. The phase of a polynomial of degree less
than `k` has `U^k` norm 1, so the hypothesis of the inverse theorem can be met. A function that correlates with such a
phase has a large norm, so the norm is not too small and neither class of polynomials is too large.
-/

noncomputable section

open BigOperators Finset ComplexConjugate

namespace GowersFour

variable {p n k : ℕ} [Fact p.Prime] {G A B : Type} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]

/-! ## Polynomials of both kinds vanish when they are differentiated -/

/-- All the `k`th derivatives vanish. -/
def Annihilated : ℕ → (G → A) → Prop
  | 0, P => ∀ x, P x = 0
  | k + 1, P => ∀ h, Annihilated k (∂ h P)

theorem annihilated_four {P : G → UnitAddCircle} : Annihilated 4 P ↔ IsNonclassicalCubic P := Iff.rfl

theorem Annihilated.comp {P : G → A} (h : Annihilated k P) (φ : A →+ B) : Annihilated k fun x => φ (P x) := by
  induction k generalizing P with
  | zero => exact fun x => (congrArg φ (h x)).trans φ.map_zero
  | succ k ih => exact fun a => fwdDiff_comp a φ P ▸ ih (h a)

theorem annihilated_of_degree {P : (Fin n → ZMod p) → ZMod p} (h : HasDegreeLE P k) : Annihilated (k + 1) P := by
  induction k generalizing P with
  | zero =>
    obtain ⟨c, constant⟩ := hasDegreeLEIn_zero_iff.1 h
    exact fun a x => by simp only [fwdDiff, constant, sub_self]
  | succ k ih => exact fun a => ih (h.difference a)

theorem annihilated_eval {P : MvPolynomial (Fin n) (ZMod p)} (h : P.totalDegree ≤ k) : Annihilated (k + 1) (P.eval ·) :=
  annihilated_of_degree ⟨P, h, fun _ => rfl⟩

/-- A cubic always passes the test. -/
theorem cubic_passes {P : MvPolynomial (Fin n) (ZMod p)} (h : P.totalDegree ≤ 3) :
    𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, (dens {x | ∂ d (∂ c (∂ b (∂ a (P.eval ·)))) x = 0} : ℝ) = 1 := by
  simp [annihilated_eval h _ _ _ _ _]

theorem toCircle_sub (s t : UnitAddCircle) : ((s - t).toCircle : ℂ) = s.toCircle * conj (t.toCircle : ℂ) := by
  rw [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]

/-! ## The norm of a polynomial phase, and of a function that correlates with it -/

variable [Fintype G]

/-- The norm is the one that the paper defines. -/
theorem gowersNorm_four (f : G → ℂ) :
    (gowersNorm 4 f ^ 16 : ℝ) = 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 x, Δ d (Δ c (Δ b (Δ a f))) x := (meanDerivative_eq 3 f).symm

theorem gowersNorm_three (f : G → ℂ) :
    (gowersNorm 3 f ^ 8 : ℝ) = 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 x, Δ c (Δ b (Δ a f)) x := (meanDerivative_eq 2 f).symm

theorem gowersNorm_const_one (k : ℕ) : gowersNorm k (fun _ : G => 1) = 1 :=
  (gowersNorm_le_one (fun _ => norm_one.le) k).antisymm (by simpa using norm_mean_le_gowersNorm k fun _ : G => 1)

/-- Dividing by the phase of a polynomial of degree less than `k` does not change the norm. -/
theorem Annihilated.gowersNorm_mul {P : G → UnitAddCircle} (h : Annihilated k P) (f : G → ℂ) :
    (gowersNorm k fun x => f x * conj ((P x).toCircle : ℂ)) = gowersNorm k f := by
  unfold gowersNorm
  congr 2
  induction k generalizing P f with
  | zero => simp [h _]
  | succ k ih =>
    refine expect_congr rfl fun a _ => ?_
    simp only [Δ_mul_conj, ← ih (h a) (Δ a f), fwdDiff, toCircle_sub]
    rfl

theorem Annihilated.gowersNorm_eq_one {P : G → UnitAddCircle} (h : Annihilated k P) :
    (gowersNorm k fun x => (P x).toCircle) = 1 := by
  rw [← h.gowersNorm_mul]
  simp only [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, gowersNorm_const_one]

/-- The converse of Theorem 1.1(b). -/
theorem Annihilated.correlation_le {P : G → UnitAddCircle} (h : Annihilated k P) (f : G → ℂ) :
    (correlation f fun x => (P x).toCircle) ≤ gowersNorm k f :=
  (norm_mean_le_gowersNorm k _).trans_eq (h.gowersNorm_mul f)

theorem gowersNorm_polynomial_phase {P : MvPolynomial (Fin n) (ZMod p)} (h : P.totalDegree ≤ k) :
    (gowersNorm (k + 1) fun x => ω (P.eval x)) = 1 :=
  ((annihilated_eval h).comp ZMod.toAddCircle).gowersNorm_eq_one

/-- The converse of Theorem 1.1(a). -/
theorem correlation_le_gowersNorm {P : MvPolynomial (Fin n) (ZMod p)} (h : P.totalDegree ≤ k) (f : (Fin n → ZMod p) → ℂ) :
    (correlation f fun x => ω (P.eval x)) ≤ gowersNorm (k + 1) f :=
  ((annihilated_eval h).comp ZMod.toAddCircle).correlation_le f

end GowersFour
