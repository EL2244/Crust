import RandomShortening.Hashing.Spans

/-!
# Bets on the next row

Suppose that, once a code has been shortened at a pool with span `U`, someone can tell the next row from a uniform
vector. They can then place a bet that is fair for a uniform vector and profitable for a row. The mean profit over the
choice of the pool is the *score* of a vector. The hashing argument will list the vectors of high score.
-/

noncomputable section

namespace RandomShortening

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]

variable (F V) in
/-- A bounded bet on the residue of a vector modulo `U`, which is fair if the vector is uniform. -/
structure Bet where
  gain : Submodule F V → V → ℝ
  bounded : ∀ U x, |gain U x| ≤ 1
  residue : ∀ U x y, x - y ∈ U → gain U x = gain U y
  fair : ∀ U, (unif V).ex (gain U) = 0

/-- The mean gain on `x`, for a pool of `b` rows. -/
def Bet.score (bet : Bet F V) (ν : Law V) (b : ℕ) (x : V) : ℝ := (randomSpan F ν b).ex fun U => bet.gain U x

end RandomShortening
