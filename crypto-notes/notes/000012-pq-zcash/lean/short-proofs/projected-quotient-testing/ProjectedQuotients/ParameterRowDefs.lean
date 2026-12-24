import ProjectedQuotients.SampleLawDefinitions
import PolyMultipliers.IntegerCertificates
/-! What a parameter row claims. Only definitions. -/
open Finset
namespace ProjQuotientTest
open PolyMultLevels (Points)

/-- The sample law. `long c₀`: one sample of degree `c`, `δ = c₀ / Q^c` (`long_sample`). `classes`: `ℓ` classes
with `∑|𝒜_l| ≤ tot` and `∏|𝒜_l| ≥ prod`, by `general_sample_names` alone. `unpacked`: the same with the bound `spFine` for
distinct exponents. `one`: one set of at least `a₀` generators, packed, with the bound `spFine`. -/
inductive Law
  | long (c₀ : ℕ)
  | classes (ℓ w' tot prod : ℕ)
  | unpacked (ℓ w' tot prod : ℕ)
  | one (ℓ w' a₀ : ℕ)

/-- A layer: `Q = 2^L`, `d = k - 1`, targets `t₁, tγ, tq` for `ε₁, ε_γ, q(A-1)` (before grinding); a pair
`(m, e)` is `m / 2^e`. The free parameters of the theorems are `r, ε' = e₁, ε'' = e₂, J₁, J₂`;
`m₀, m₁` only steer the checker. -/
structure Row where
  (n d L s A c r₀ c' r : ℕ)
  law : Law
  pts : Points
  (t₁ tγ tq e₁ e₂ : ℕ × ℕ)
  (m₀ m₁ J₁ J₂ : ℕ)

/-- `m / 2^e`. -/
def dy (t : ℕ × ℕ) : ℚ := t.1 / (2 ^ t.2 : ℕ)

namespace Row
variable (x : Row)
def Q : ℕ := 2 ^ x.L
/-- The cap: `𝗐₀` for `s = 1`, else `ε'`. -/
noncomputable def cap : ℝ := if x.s = 1 then w0 x.Q x.n x.s else dy x.e₁
noncomputable def ω : ℝ := omega x.Q x.n x.s x.c x.cap
/-- `j_ν`: `J₁` for the largest cost, `J₂` for the others. -/
def j (ν : ℕ) : ℕ := if ν = min x.r (x.A - x.d - 2) then x.J₁ else x.J₂
/-- `ε₁` of `general_sample_names` at this row. -/
noncomputable def epsG1 (col sp : ℕ → ℝ) : ℝ :=
  epsLongG x.Q x.n x.d x.s x.A x.r (dy x.e₁) (dy x.e₂) x.cap col x.j sp

/-- The hypotheses of `long_sample` and `general_sample_names` on the numbers. -/
structure Fits : Prop where
  hA : x.d + 1 + x.r ≤ x.A
  hc : 2 ≤ x.c
  hc' : 2 ≤ x.c'
  hn : x.n ≤ x.Q ^ x.s
  h1 : (0 : ℝ) < dy x.e₁
  h2 : (0 : ℝ) < dy x.e₂
  h3 : dy x.e₁ ≤ x.cap
  h4 : x.cap ≤ w0 x.Q x.n x.s
  hω : x.ω ≤ 1
  hj : ∀ ν ∈ costs x.d x.A x.r, ν + 2 ≤ x.j ν ∧ x.d + x.j ν ≤ x.A

/-- `ε₁` is below its target. For a long sample, `a` is the number of generators used, and the share
`2 Q^(⌊c/2⌋ - c)` of non-generators is added. -/
def First : Law → Prop
  | .long c₀ => x.r < x.c ∧ ∀ a : ℕ, x.Q ^ x.c ≤ a + 2 * x.Q ^ (x.c / 2) →
      epsLong x.Q x.n x.d x.s x.A x.r (dy x.e₁) (dy x.e₂) a (c₀ / x.Q ^ x.c) +
        2 * x.Q ^ (x.c / 2) / x.Q ^ x.c ≤ dy x.t₁
  | .classes ℓ w' tot prod => ∀ a : Fin ℓ → ℕ, ∑ l, a l ≤ tot → prod ≤ ∏ l, a l →
      x.epsG1 (fun db => Ecl a db ((w' - 1 : ℕ) / x.Q ^ x.c + x.ω ^ x.c))
        (fun ν => sp1 x.Q ν (Ecl a (x.j ν - 2) ((w' - 1 : ℕ) / x.Q ^ x.c))) ≤ dy x.t₁
  | .unpacked ℓ w' tot prod => ∀ a : Fin ℓ → ℕ, ∑ l, a l ≤ tot → prod ≤ ∏ l, a l →
      x.epsG1 (fun db => Ecl a db ((w' - 1 : ℕ) / x.Q ^ x.c + x.ω ^ x.c))
        (fun ν => spFine x.Q ℓ (2 * x.c - 2) (x.j ν) ν (Ecl a (x.j ν - 2) (w' / x.Q ^ x.c))) ≤ dy x.t₁
  | .one ℓ w' a₀ => ∀ a : ℕ, a₀ ≤ a →
      x.epsG1 (fun db => Eone ℓ x.c a db ((w' - 1 : ℕ) / x.Q ^ x.c + x.ω ^ x.c))
        (fun ν => spFine x.Q ℓ (2 * x.c ^ 2 - 2 * x.c) (x.j ν) ν (Eone ℓ x.c a (x.j ν) (w' / x.Q ^ x.c))) ≤
        dy x.t₁

/-- The row fits the theorems, and its three errors are below their targets, each on its own. -/
def Holds : Prop :=
  x.Fits ∧ x.First x.law ∧ epsG x.Q x.n x.d x.s x.A x.r x.r₀ x.c' (dy x.e₁) (dy x.e₂) ≤ dy x.tγ ∧
    x.pts.q (x.A - 1) ≤ dy x.tq
end Row
end ProjQuotientTest
