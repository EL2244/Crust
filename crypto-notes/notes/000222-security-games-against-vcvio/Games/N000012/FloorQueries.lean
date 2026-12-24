import SignatureFloors.PolynomialQueries
import Games.N000012.Floors
/-! Note 000012, signature floors: the bound on queries. -/
open PlainSigFloors
namespace Games.N000012.Floors

/-- The floor on verifier queries, with the level taken in the layer's game. -/
theorem queries (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c lam0 : ℝ, 0 < c ∧
    ∀ (X Y M R0 R C SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] [Fintype C]
      (sc : CScheme X Y M R0 R C SK PK S) (Q0 q v qs : ℕ) (lam : ℝ), lam0 ≤ lam → PolyRange d ε lam Q0 q qs M → sc.Joint Q0 q v →
      1 / 2 ≤ sc.alpha → Level sc lam qs → c * lam ^ 2 / Real.logb 2 lam ^ 2 ≤ v := by
  simpa only [level_iff] using polyQueries d ε hε

end Games.N000012.Floors
