import SearchToDecision.Analysis.Noise

/-!
# The Gowers norm (Lemma 11.1)

The Gowers norm of a function is large when the function has a large Fourier coefficient, and a circuit can estimate it without
locating the coefficient. We apply it to the values of an invariant on the neighbors of one code.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

section
variable {G : Type} [AddCommGroup G] [Finite G]

/-- The fourth power of the Gowers `U²` norm. -/
def gowers (φ : G → ℝ) : ℝ := 𝔼 y : G, 𝔼 y' : G, (𝔼 x : G, φ (x + y) * φ (x + y')) ^ 2

/-- The Cauchy–Schwarz inequality removes a bounded factor. -/
theorem sq_ex_mul_bounded_le {Ω : Type*} (μ : Law Ω) (f : Ω → ℝ) {α : Ω → ℝ} (hα : ∀ u, |α u| ≤ 1) :
    (μ.ex fun u => f u * α u) ^ 2 ≤ μ.ex fun u => f u ^ 2 :=
  (μ.ex_mul_sq_le f α).trans (mul_le_of_le_one_right (μ.ex_nonneg _ fun _ => sq_nonneg _) (ex_sq_le_one μ hα))

/-- **Lemma 11.1(i).** The Gowers norm controls the correlation of `φ (u + v)` with products. -/
theorem pow_four_le_gowers (φ : G → ℝ) {α β : G → ℝ} (hα : ∀ u, |α u| ≤ 1) (hβ : ∀ v, |β v| ≤ 1) :
    (𝔼 u : G, 𝔼 v : G, φ (u + v) * α u * β v) ^ 4 ≤ gowers φ := by
  have remove_α : (𝔼 u : G, 𝔼 v : G, φ (u + v) * α u * β v) ^ 2 ≤
      𝔼 v : G × G, (𝔼 u : G, φ (u + v.1) * φ (u + v.2)) * (β v.1 * β v.2) :=
    calc (𝔼 u : G, 𝔼 v : G, φ (u + v) * α u * β v) ^ 2
        = (𝔼 u : G, (𝔼 v : G, φ (u + v) * β v) * α u) ^ 2 := by simp only [← Law.ex_mul_const, mul_right_comm _ (α _)]
      _ ≤ 𝔼 u : G, (𝔼 v : G, φ (u + v) * β v) ^ 2 := sq_ex_mul_bounded_le _ _ hα
      _ = 𝔼 u : G, 𝔼 v : G × G, φ (u + v.1) * φ (u + v.2) * (β v.1 * β v.2) := Law.ex_congr _ fun u => by
        rw [sq, ← Law.ex_prod_mul, unif_prod_unif]
        exact Law.ex_congr _ fun v => mul_mul_mul_comm ..
      _ = _ := (Law.ex_comm ..).trans (Law.ex_congr _ fun v => Law.ex_mul_const ..)
  calc (𝔼 u : G, 𝔼 v : G, φ (u + v) * α u * β v) ^ 4
      = ((𝔼 u : G, 𝔼 v : G, φ (u + v) * α u * β v) ^ 2) ^ 2 := pow_mul _ 2 2
    _ ≤ (𝔼 v : G × G, (𝔼 u : G, φ (u + v.1) * φ (u + v.2)) * (β v.1 * β v.2)) ^ 2 := by gcongr
    _ ≤ 𝔼 v : G × G, (𝔼 u : G, φ (u + v.1) * φ (u + v.2)) ^ 2 :=
      sq_ex_mul_bounded_le _ _ fun v => abs_mul_le_one (hβ _) (hβ _)
    _ = gowers φ := ex_unif_pair _

end

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι]

/-- The Gowers norm of the values of `f` after `m` steps from `Y`, less their mean. The paper writes `Qₘ f (Y)`. -/
def localGowers (m : ℕ) (f : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : ℝ :=
  gowers fun x : Matrix ρ (Fin m) F × Matrix (Fin m) ι F => f (Y + x.1 * x.2) - T m f Y

/-- `f` is `θ`-Gowers-uniform of width `m` at `Y`. -/
def UniformAt (θ : ℝ) (m : ℕ) (f : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : Prop := localGowers m f Y ≤ θ ^ 4

end SearchToDecision
