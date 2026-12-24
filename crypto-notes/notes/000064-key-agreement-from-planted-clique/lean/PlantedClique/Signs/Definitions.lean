import PlantedClique.Basic

/-!
# Signs in place of Gaussians (Section 8.2)

A normalized sum of many slightly biased signs behaves like a number plus Gaussian noise. Independent signs with given
means, the paper's Sg(μ), are `signs μ` of the companion note 000188. As in the paper, a mean outside [-1, 1] is clipped.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset

variable {I J R : Type} [Fintype I] [Fintype R]

/-- An array with two indices, as a matrix. -/
def mat (G : I × J → ℝ) : Matrix I J ℝ := .of fun i j => G (i, j)

/-- The array c φᵀ. -/
def outer (c : I → ℝ) (φ : J → ℝ) (q : I × J) : ℝ := c q.1 * φ q.2

/-- **Definition 8.3(b).** The paper's sum(y): each row of signs is added up and divided by the root of its length. -/
def rowSum (y : I × R → Bool) (i : I) : ℝ := (∑ r, sgn (y (i, r))) / √(Fintype.card R)

/-- **Definition 8.3(b).** The paper's B_K, a substitute for a standard Gaussian vector. -/
def noise (K : ℕ) (I : Type) [Fintype I] : Law (I → ℝ) := (unif (I × Fin K → Bool)).map rowSum

/-- **Definition 8.3(c).** The paper's Sg_K(u): each entry of `u` is spread over `K` slightly biased signs. -/
def spread (K : ℕ) (u : I → ℝ) : Law (I × Fin K → Bool) := signs fun q => u q.1 / √K

/-- The sums of these signs, a substitute for `u` plus standard Gaussian noise. -/
def noisyCopy (K : ℕ) (u : I → ℝ) : Law (I → ℝ) := (spread K u).map rowSum

/-- **Definition 8.3(d).** The paper's Msg(u): a noisy copy of `u`, with each entry rounded to one sign. -/
def message (K : ℕ) (ν : ℝ) (u : I → ℝ) : Law (I → Bool) := (noisyCopy K u).bind fun y => signs fun i => y i / ν

end PlantedClique
