import HypercubeSlicing.Slicing.Influence
import HypercubeSlicing.Slicing.Exponents

/-!
# The experiment (Section 3.1)

Draw a vector `k` of exponents, form the polynomial `P_k = ∏ g, ℓ_g ^ k g`, and draw a vertex `x` with probability
proportional to `P_k(x)²`.
-/

noncomputable section

namespace HypercubeSlicing

open Finset Cube

variable {ι : Type} [Fintype ι] {m : ℕ} (ℓ : Fin m → Hyperplane ι)

/-- None of the hyperplanes passes through a vertex. -/
def MissesVertices : Prop := ∀ g x, (ℓ g).eval x ≠ 0

/-- The polynomial `P_k`. -/
def P (k : Fin m → ℕ) (x : Vertex ι) : ℝ := ∏ g, (ℓ g).eval x ^ k g

theorem degreeLE_P (k : Fin m → ℕ) : DegreeLE (P ℓ k) (∑ g, k g) :=
  DegreeLE.prod fun g _ => ((ℓ g).degreeLE_eval.pow (k g)).mono (mul_one _).le

theorem P_add (k l : Fin m → ℕ) (x : Vertex ι) : P ℓ (k + l) x = P ℓ k x * P ℓ l x := by
  simp only [P, Pi.add_apply, pow_add, prod_mul_distrib]

/-- Lowering the `g`th exponent divides the polynomial by `ℓ_g`. -/
theorem P_eq_mul_quotient {k : Fin m → ℕ} (hk : AllPositive k) (g : Fin m) (x : Vertex ι) :
    P ℓ k x = (ℓ g).eval x * P ℓ (k - e g) x := by
  conv_lhs => rw [← add_tsub_cancel_of_le (hk.e_le g), P_add]
  simp [P, Pi.single_apply]

variable {ℓ} in
theorem MissesVertices.P_ne_zero (hℓ : MissesVertices ℓ) (k : Fin m → ℕ) (x : Vertex ι) : P ℓ k x ≠ 0 :=
  prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (hℓ g x)

variable [DecidableEq ι]

/-- The joint distribution `p` of the pair `(k, x)`. -/
def experiment (ν : Law (Fin m → ℕ)) : Law ((Fin m → ℕ) × Vertex ι) :=
  ν.bind fun k => (weightedBy (P ℓ k)).map fun x => (k, x)

theorem mass_experiment (ν : Law (Fin m → ℕ)) (k : Fin m → ℕ) (x : Vertex ι) :
    (experiment ℓ ν).mass (k, x) = ν.mass k * (weightedBy (P ℓ k)).mass x := by
  rw [ν.mass_def, ν.pr_eq, ← Law.ex_mul_const, experiment, Law.mass_bind]
  refine ν.ex_congr fun l => ?_
  by_cases same : l = k <;> simp [Law.mass_def, same]

theorem pr_experiment_exponents (ν : Law (Fin m → ℕ)) (E : (Fin m → ℕ) → Prop) :
    (experiment ℓ ν).pr (fun (k, _) => E k) = ν.pr E :=
  ν.ex_congr fun k => by by_cases h : E k <;> simp [h]

/-- The squared norm of the quotient `P_k / ℓ_g`, when `ℓ_g` is scaled so that its step in direction `i` is 1. -/
def quotientSize (i : ι) (k : Fin m → ℕ) (g : Fin m) : ℝ := (ℓ g).w i ^ 2 * normSq (P ℓ (k - e g))

/-- Some quotient `P_k / ℓ_g` puts its weight much closer to the `g`th hyperplane than one step in direction `i`. The
positive vectors with this property form the set `B` of the paper. -/
def SmallSpread (i : ι) (k : Fin m → ℕ) : Prop := ∃ g, 8 * normSq (P ℓ k) ≤ quotientSize ℓ i k g

end HypercubeSlicing
