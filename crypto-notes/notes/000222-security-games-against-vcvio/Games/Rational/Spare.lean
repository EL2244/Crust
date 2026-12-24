import Games.Rational.Game
/-! An oracle of which some points belong to the game and the others to the solver. Core Lean. -/
namespace Games.Rational

/-- The point `p` is the input `x` of the game's oracle if `inH p = some x`, and else a point of a random oracle with the table `τ`. -/
def spare {X H Y : Type} [DecidableEq X] (u : List Y) (inH : X → Option H) (τ : Table X Y) (p : X) : Prog H Y (Y × Table X Y) :=
  match inH p with
  | some x => .ask x fun y => .ret (y, τ)
  | none => .coin (lazy u τ p) .ret

end Games.Rational
