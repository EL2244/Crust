import LinearLength.Background.Hypergraph
import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding

/-! # Coefficients and noise -/

noncomputable section

namespace LinearLength
open Finset

variable {K : Type} [Field K] [Finite K] {κ : Law K} {η τ : ℝ} {c : K}

@[simp] theorem mem_support_nonzero : c ∈ (nonzero K).support ↔ c ≠ 0 :=
  mem_support_law.trans isUnit_iff_ne_zero

theorem mass_nonzero_le [Fintype K] (c : K) : (nonzero K).mass c ≤ 1 / (Fintype.card K - 1) := by
  classical
  have units : (Fintype.card K - 1 : ℝ) = Fintype.card Kˣ := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [units]
  obtain rfl | hc := eq_or_ne c 0
  · exact (Law.pr_eq_zero (unif Kˣ) Units.ne_zero).trans_le (one_div_nonneg.2 (Nat.cast_nonneg _))
  · exact (Law.pr_mono (unif Kˣ) fun _ => Units.ext (v := Units.mk0 c hc)).trans_eq (pr_unif_eq _)

theorem nonzero_map_mul (hc : c ≠ 0) : (nonzero K).map (c * ·) = nonzero K :=
  congrArg (·.map Units.val) (law_mul_left (Units.mk0 c hc))

theorem unif_map_mul (hc : c ≠ 0) : (unif K).map (c * ·) = unif K := law_bijective (mulLeft_bijective₀ c hc)

theorem corrupt_eq (η : ℝ) (y : K) :
    corrupt η y = (coin η).bind fun corrupted => (unif K).map fun u => if corrupted then u else y := rfl

theorem noisyEquation_eq (κ : Law K) (η : ℝ) (x : Fin 3 → K) :
    noisyEquation κ η x = (κ.iid (Fin 3)).bind fun c => (corrupt η (∑ i, c i * x i)).map (c, ·) := rfl

theorem pr_corrupt_ne (nonneg : 0 ≤ η) (y : K) : (corrupt η y).pr (· ≠ y) ≤ η := by
  classical
  obtain large | small := le_total 1 η
  · exact (Law.pr_le_one ..).trans large
  rw [corrupt_eq, Law.pr_bind, ex_coin nonneg small]
  simpa [Law.pr_pure] using mul_le_of_le_one_right nonneg (Law.pr_le_one (unif K) (· ≠ y))

/-- The noisy equations for one value `x` of the secret. -/
def equationsOf (H : Triples) (κ : Law K) (η : ℝ) (x : H.Unknown → K) : Law (H.Edge → Equation K) :=
  Law.pi fun e => noisyEquation κ η fun i => x (H.unknown e i)

theorem noisyEquations_eq (H : Triples) (κ : Law K) (η : ℝ) :
    noisyEquations H κ η = (unif (H.Unknown → K)).bind (equationsOf H κ η) := rfl

@[simp] theorem corrupt_one (y : K) : corrupt 1 y = unif K := by simp [corrupt_eq]

theorem noisyEquation_one (κ : Law K) (x : Fin 3 → K) : noisyEquation κ 1 x = randomEquation κ := by
  simp only [noisyEquation_eq, corrupt_one, randomEquation, Law.prod]

/-- Random equations are noisy equations at the noise rate `1`. -/
theorem noisyEquations_one (H : Triples) (κ : Law K) : noisyEquations H κ 1 = randomEquations H κ := by
  simp only [noisyEquations, noisyEquation_one, Law.bind_eq, Law.bind_const, randomEquations]

open Classical in
/-- The equations that `x` violates. -/
def errors (H : Triples) (x : H.Unknown → K) (y : H.Edge → Equation K) : Finset H.Edge :=
  {e | (y e).2 ≠ ∑ i, (y e).1 i * x (H.unknown e i)}

omit [Finite K] in
@[simp] theorem mem_errors {H : Triples} {x : H.Unknown → K} {y : H.Edge → Equation K} {e : H.Edge} :
    e ∈ errors H x y ↔ (y e).2 ≠ ∑ i, (y e).1 i * x (H.unknown e i) := by simp [errors]

/-- The fraction of errors is rarely much above the noise rate. -/
theorem pr_many_errors (H : Triples) (κ : Law K) (x : H.Unknown → K) (hη : 0 ≤ η) (hτ : 0 ≤ τ) :
    (equationsOf H κ η x).pr (fun y => (η + τ) * H.M ≤ #(errors H x y)) ≤ Real.exp (-(2 * τ ^ 2 * H.M)) := by
  classical
  rw [mul_right_comm, mul_comm (η + τ)]
  exact Law.hoeffding_count_upper (fun e => noisyEquation κ η fun i => x (H.unknown e i)) univ
    (fun e y => y.2 ≠ ∑ i, y.1 i * x (H.unknown e i)) (p := η)
    (fun e _ => (κ.iid (Fin 3)).ex_le_const fun _ => pr_corrupt_ne hη _) hτ

end LinearLength
