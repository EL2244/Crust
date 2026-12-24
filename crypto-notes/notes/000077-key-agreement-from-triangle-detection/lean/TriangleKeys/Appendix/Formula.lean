import TriangleKeys.Appendix.Square

/-!
# The formula of Proposition A.3

These are the quantities of Section A.3, under the paper's names. The directions are numbered from 0, and `cyclic j u v w`
is the component with the level `u` in the direction `j` and the levels `v` and `w` in the next two.
-/

noncomputable section
namespace TriangleKeys.Appendix
open Finset Real

/-- The contribution of one probability to an entropy. -/
def entropyTerm (x : ℝ) : ℝ := x * -logb 2 x

/-- The minimum over the three directions. -/
def least (x : Fin 3 → ℝ) : ℝ := min (x 0) (min (x 1) (x 2))

/-- The integer `q` and the eighteen real parameters. Only the levels 0 to 4 of `p` matter. -/
structure Parameters where
  q : ℕ
  p : Fin 3 → ℕ → ℝ
  r : Fin 3 → ℝ
  q_pos : 0 < q

namespace Parameters
variable (P : Parameters)

def weight (e : Levels) : ℝ := exp (P.p 0 (e 0) + P.p 1 (e 1) + P.p 2 (e 2))

def μ (e : Levels) : ℝ := P.weight e / ∑ u ∈ range 5, ∑ v ∈ range (5 - u), P.weight (cyclic 0 u v (4 - u - v))

def marginal (j : Fin 3) (u : ℕ) : ℝ := ∑ v ∈ range (5 - u), P.μ (cyclic j u v (4 - u - v))

def m (j : Fin 3) : ℝ := P.μ (cyclic j 2 1 1)

def β (j : Fin 3) : ℝ := 1 / (2 + 2 * exp (-P.r j))

def η' : ℝ := least fun j => ∑ u ∈ range 5, entropyTerm (P.marginal j u)

def η'' : ℝ := least fun j => P.m j * (2 * entropyTerm (P.β j) + entropyTerm (1 - 2 * P.β j)) + P.m (j + 1) + P.m (j + 2)

def ℓ (j : Fin 3) : ℝ := ∑ v ∈ range 5, P.μ (cyclic j 0 v (4 - v)) * logb 2 (Λ P.q v) +
  (2 * P.β j * P.m j + (1 - 2 * P.β (j + 1)) * P.m (j + 1) + (1 - 2 * P.β (j + 2)) * P.m (j + 2)) * logb 2 P.q

/-- The right side of Proposition A.3. -/
def bound (a b c : ℝ) : ℝ := (2 * logb 2 (P.q + 2) - P.η' - P.η'') / min (P.ℓ 0 / a) (min (P.ℓ 1 / b) (P.ℓ 2 / c))

end TriangleKeys.Appendix.Parameters
