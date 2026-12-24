import Garbling.Blind.Requests
import Garbling.Common.Guessing

/-!
# The parameters

They play the roles of those in Table 1, with `ε₁ ≪ ε₂ ≪ ε₃ ≪ ε₄ ≪ 1 / M ≪ ε₅`, where `M` is the number of decoys. The
gaps between them are wider than in the paper, because we spend a factor `n` wherever that saves a constant or an
argument. Each is `n ^ (-k)` for the following `k`.

|       | `ε₁` | `ε₂` | `ε₃` | `ε₄` | `1 / M` | `1 / d` | `ε₅` |
|:------|-----:|-----:|-----:|-----:|--------:|--------:|-----:|
| paper |  400 |  158 |  155 |  145 |     130 |      47 |   14 |
| here  |  794 |  388 |  376 |  363 |     346 |     100 |    4 |

The final bound is still `n ^ 835`, because we count Eve's cost more finely. The paper squares the number of all her
operations, which is about `1 / ε₁`. But she tries `Reveal` only on pairs of programmed evaluations, and there are only
about `1 / ε₂` of these evaluations.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

namespace Setting
variable (σ : Setting)

/-- `n ^ (-k)`. -/
def inv (k : ℕ) : ℝ := 1 / (σ.n : ℝ) ^ k

/-- A view reserves the queries that it predicts with probability `1 / d`. -/
def d : ℕ := σ.n ^ 100
/-- The threshold for publishing in a decoupling step. -/
def ε₁ : ℝ := σ.inv 794
/-- The threshold for programming an evaluation. -/
def ε₂ : ℝ := σ.inv 388
/-- The threshold for publishing in a message step or a programming step. -/
def ε₃ : ℝ := σ.inv 376
/-- The threshold for deferring an evaluation. -/
def ε₄ : ℝ := σ.inv 363
/-- The threshold for publishing a deferred query. -/
def ε₅ : ℝ := σ.inv 4
/-- The largest weight after a decoupling step, which is a little above `1 / M`. -/
def ρ : ℝ := σ.inv 343
/-- What one step may add to the potential `Φ`. -/
def drift : ℝ := (σ.d : ℝ) ^ 2 * σ.ε₄ * σ.inv 11

/-- `n` is large, and the threshold for large shapes and the price of a value are chosen to suit the parameters. -/
structure Tuned : Prop where
  large : 1000 ≤ σ.n
  x_eq : σ.x = σ.n ^ 100
  Λ_eq : σ.Λ = σ.n ^ 415
  /-- The event (Collision) is too rare to matter. -/
  collision : σ.table.pr (¬CollisionFree σ.x ·) ≤ σ.inv 900

end Setting

end Garbling.Blind
