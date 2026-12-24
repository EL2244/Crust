import RedrawFloors.LevelFloorStatements
/-! # Theorem 12, second claim (S = 2^lam, with `Level`) -/
noncomputable section
namespace PlainSigFloors

/-- For N signatures, N^2 ≤ S, s = ln S, x = ln N: q ≥ (1-ε) s x/(ln 2 (1 + 3x/(s-x))).
With x = o(s) this gives (1/ln 2 - o(1)) ln S ln N. -/
def LogQueryFloor : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty M] [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (Q0 qS v q N : ℕ) (lam : ℝ),
    sc.Bounds Q0 qS v → Q0 ≤ q → qS + v ≤ q → 1 ≤ q → sc.alpha = 1 →
    (2 : ℝ) ^ (2 * lam) ≤ Fintype.card M → N0 ≤ N → (N : ℝ) ^ 2 ≤ 2 ^ lam → sc.Level lam N →
    (1 - ε) * (lam * Real.log 2) * Real.log N
      / (Real.log 2 * (1 + 3 * Real.log N / (lam * Real.log 2 - Real.log N))) ≤ q

/-- The two constants of the page, for Q → ∞. -/
def LogQueryFloorConst : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (T0 : ℕ) (η : ℝ), 0 < η ∧ ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y]
    [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S)
    (Q0 qS v q T : ℕ) (lam : ℝ),
    sc.Bounds Q0 qS v → Q0 ≤ q → qS + v ≤ q → 1 ≤ q → sc.alpha = 1 →
    (2 : ℝ) ^ (2 * lam) ≤ Fintype.card M → T0 ≤ T → (T : ℝ) ≤ 2 ^ lam → sc.Level lam T →
    (Real.log 2 / 8 - ε) * lam * Real.logb 2 T ≤ q ∧
    (Real.logb 2 T ≤ η * lam → (Real.log 2 - ε) * lam * Real.logb 2 T ≤ q)
end PlainSigFloors
