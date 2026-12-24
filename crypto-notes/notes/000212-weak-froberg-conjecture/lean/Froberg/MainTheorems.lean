import Froberg.Statements
import Froberg.Background.ChangeOfRing
import Froberg.Duality
import Froberg.Induction
/-!
# Theorems 1.1 and 1.2

Both theorems are about the number h_D, the least that an admissible module leaves in degree D for each generator.
The induction of Section 9 shows that the h_D are the coefficients of Fröberg's series. Admissible modules are
commuting matrices of linear forms, which gives Theorem 1.2, and forms do no better than powers of such matrices,
which gives Theorem 1.1.
-/
namespace Froberg
open Dual
open PowerSeries (coeff)
universe u

/-- **Theorem 1.2.** Matrices approach Fröberg's series. -/
theorem matrices_approach_series : MatricesApproachSeries.{u} := fun F _ _ n _ d hd D => by
  rw [← hInf_eq_truncation F n d hd D]
  exact isGLB_hInf d D

/-- By Corollary 8.6, one tuple of matrices comes within ε of the series in all the degrees up to `D` at once. -/
theorem one_tuple_approaches_series (F : Type u) [Field F] [Infinite F] (n m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i)
    (D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ Y : CommutingTuple (Poly.forms F n) (fun _ : Fin m => 1), ∀ e ≤ D,
      coeff e (normalizedSeries (Poly.forms F n) fun i => Y.matrix i ^ d i) ≤
        coeff e (truncation (regularSeries n d)) + ε := by
  obtain ⟨Z, _, _, _, -, close⟩ := minimizing_module F n (ι := Fin (D + 1)) (fun _ => Finset.univ) (fun _ => d)
    (fun e => e) (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) hε
  obtain ⟨Y, hY⟩ := Z.exists_tuple
  refine ⟨Y, fun e he => ?_⟩
  rw [← hInf_eq_truncation F n d hd e]
  exact le_of_mul_le_mul_right ((hY d e).trans (defectLE_zero_iff.1 (close ⟨e, Nat.lt_succ_of_le he⟩))) Z.rank_pos

/-- **Theorem 1.1.** Fröberg's series is a lower bound in every degree. -/
theorem froberg_bound : FrobergBound.{u} := fun F _ n _ d f hd hf D =>
  let K := AlgebraicClosure F
  have extend := Poly.isSpanningHom_map F K n
  calc coeff D (truncation (regularSeries n d))
    _ = hInf K n Finset.univ d D := (hInf_eq_truncation K n d hd D).symm
    _ ≤ coeff D (hilbertSeries (Poly.forms K n) fun i => MvPolynomial.map (algebraMap F K) (f i)) :=
      hInf_le_hilbertSeries (fun i => extend.mem (hf i)) D
    _ ≤ coeff D (hilbertSeries (Poly.forms F n) f) := extend.hilbertSeries_le f D

end Froberg
