import SignatureFloors.PolynomialLength
import SignatureFloors.PolynomialAdaptive
import Games.N000012.Floors
/-! Note 000012, signature floors: the bounds on length. -/
open PlainSigFloors
namespace Games.N000012.Floors

/-- The floor on length for verifiers with fixed queries, with the level taken in the layer's game. -/
theorem length (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c lam0 : ℝ, 0 < c ∧
    ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
      (sc : PlainSigFloors.Scheme X Y M R0 R SK PK S) (S0 : Finset S) (Q0 q qs l : ℕ) (lam : ℝ), lam0 ≤ lam →
      PolyRange d ε lam Q0 q qs M → sc.Joint Q0 q q → 1 / 2 ≤ sc.alpha → Level (plain sc) lam qs → sc.DetQuery →
      (∀ r0 f m r, (sc.Sign (sc.sk r0 f) m r).run f ∈ S0) → S0.card ≤ 2 ^ (l + 1) → c * lam ^ 3 / Real.logb 2 lam ^ 2 ≤ l := by
  simpa only [← level_iff, plain_euf] using polyLength d ε hε

/-- The floor on length for adaptive verifiers, with the level taken in the layer's game. -/
theorem adaptive (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c lam0 : ℝ, 0 < c ∧
    ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
      (sc : PlainSigFloors.Scheme X Y M R0 R SK PK S) (S0 : Finset S) (Q0 q v qs l : ℕ) (lam : ℝ), lam0 ≤ lam →
      PolyRange d ε lam Q0 q qs M → sc.Joint Q0 q v → sc.Ans q → 1 / 2 ≤ sc.alpha → Level (plain sc) lam qs →
      (∀ r0 f m r, (sc.Sign (sc.sk r0 f) m r).run f ∈ S0) → S0.card ≤ 2 ^ (l + 1) →
      c * lam ^ 3 / Real.logb 2 lam ^ 2 ≤ l + v * Real.logb 2 lam := by
  simpa only [← level_iff, plain_euf] using polyAdaptive d ε hε

end Games.N000012.Floors
