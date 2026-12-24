import Mathlib

/-!
# Definitions

Everything that the statements mention: two-way automata, layered graphs, and systems of linear equations.
The Sakoda–Sipser conjecture itself needs only the first of the three parts.

An alphabet is a type `α`, a word is a `List α`, and an automaton with `s` states has the type of states `Fin s`.
Languages (`Language α`) and one-way nondeterministic automata (`NFA α K`) are Mathlib's.
-/

namespace TwoWayAutomata

variable {α K H : Type}

/-! ## Two-way automata (Section 3.1) -/

/-- What a cell of the tape holds: `⊢`, a letter, or `⊣`. -/
inductive TapeSymbol (α : Type)
  | leftEnd
  | letter (a : α)
  | rightEnd

/-- The cells `0, …, n + 1` hold `⊢ w₁ ⋯ wₙ ⊣`. The head never reaches any other cell. -/
def tape (w : List α) : ℕ → TapeSymbol α
  | 0 => .leftEnd
  | i + 1 => if _ : i < w.length then .letter w[i] else .rightEnd

/-- A movement of the head. -/
inductive Move
  | left
  | stay
  | right

/-- The cell that a movement leads to. -/
def Move.apply : Move → ℕ → ℕ
  | left, i => i - 1
  | stay, i => i
  | right, i => i + 1

/-- One step of a two-way automaton: it enters the state `r` and moves its head, or it halts. -/
inductive Transition (K : Type)
  | go (r : K) (d : Move)
  | accept
  | reject

/-- A two-way deterministic automaton. The only restriction is that the head does not pass the end markers. -/
structure TwoDFA (α K : Type) where
  start : K
  δ : K → TapeSymbol α → Transition K
  not_left : ∀ p r, δ p .leftEnd ≠ .go r .left
  not_right : ∀ p r, δ p .rightEnd ≠ .go r .right

/-- On input `w`, started in the state `p` on the cell `i`, the automaton accepts after finitely many steps. -/
inductive TwoDFA.AcceptsFrom (M : TwoDFA α K) (w : List α) : K → ℕ → Prop
  | accept {p i} : M.δ p (tape w i) = .accept → AcceptsFrom M w p i
  | go {p i r d} : M.δ p (tape w i) = .go r d → AcceptsFrom M w r (d.apply i) → AcceptsFrom M w p i

/-- The language of the automaton. On the other words it may reject or run forever. -/
def TwoDFA.accepts (M : TwoDFA α K) : Language α := {w | M.AcceptsFrom w M.start 0}

/-- A two-way nondeterministic automaton has a set of possible transitions in place of a single one. -/
structure TwoNFA (α K : Type) where
  start : K
  δ : K → TapeSymbol α → Set (Transition K)
  not_left : ∀ p r, .go r .left ∉ δ p .leftEnd
  not_right : ∀ p r, .go r .right ∉ δ p .rightEnd

/-- On input `w`, some computation from the state `p` on the cell `i` accepts. -/
inductive TwoNFA.AcceptsFrom (N : TwoNFA α K) (w : List α) : K → ℕ → Prop
  | accept {p i} : .accept ∈ N.δ p (tape w i) → AcceptsFrom N w p i
  | go {p i r d} : .go r d ∈ N.δ p (tape w i) → AcceptsFrom N w r (d.apply i) → AcceptsFrom N w p i

/-- The language of the automaton. -/
def TwoNFA.accepts (N : TwoNFA α K) : Language α := {w | N.AcceptsFrom w N.start 0}

/-! ## Layered graphs (Section 1) -/

/-- A Boolean matrix on a set `H` of lanes, identified with the set of positions `(u, v)` of its ones. These are the
edges from one column of a layered graph to the next. -/
abbrev BoolMatrix (H : Type) := SetRel H H

/-- The product of Boolean matrices is the composition of relations: `A * B` has the edge `(x, z)` if, for some `y`,
`A` has the edge `(x, y)` and `B` has the edge `(y, z)`. -/
scoped instance : Monoid (BoolMatrix H) where
  one := SetRel.id
  mul := SetRel.comp
  one_mul := SetRel.id_comp
  mul_one := SetRel.comp_id
  mul_assoc := SetRel.comp_assoc

namespace BoolMatrix

/-- The matrix of a permutation of the lanes, with the edges `(x, g x)`. -/
def perm (g : Equiv.Perm H) : BoolMatrix H := Function.graph g

/-- `I + E_uv`: all lanes run straight, and one more edge leads from `u` to `v`. -/
def addEdge (u v : H) : BoolMatrix H := SetRel.id ∪ {(u, v)}

/-- `I - E_zz`: all lanes run straight, except that the lane `z` is broken. -/
def breakLane (z : H) : BoolMatrix H := SetRel.id \ {(z, z)}

end BoolMatrix

open BoolMatrix in
/-- The alphabet `Σ_h`: swap two lanes, rotate all the lanes, add an edge, break a lane.
The lanes are numbered from `0`. -/
def fourLetters (h : ℕ) [NeZero h] : Set (BoolMatrix (Fin h)) :=
  {perm (Equiv.swap 0 1), perm (finRotate h), addEdge 0 1, breakLane 0}

/-- One-way liveness over an alphabet `Γ` of matrices (the paper's `Σ`): the words whose product is not the zero matrix,
which are those in which a path runs from the first column to the last. -/
def Live (Γ : Set (BoolMatrix H)) : Language Γ := {w | (w.map Subtype.val).prod ≠ ∅}

/-- The automaton that guesses a path, when each letter `a` stands for the matrix `layer a`. Its states are the lanes,
and all of them are initial and accepting. -/
def guessPath (layer : α → BoolMatrix H) : NFA α H where
  start := Set.univ
  step x a := {y | (x, y) ∈ layer a}
  accept := Set.univ

/-! ## Systems of linear equations (Section 6) -/

/-- A system in which each letter and each end marker imposes homogeneous linear equations on the vectors at its ends.
A set of equations is given by its space of solutions. Those of the left end marker also involve one given scalar. -/
structure LinearSystem (F α V : Type) [Field F] [AddCommGroup V] [Module F V] where
  leftEnd : Submodule F (F × V)
  letter : α → Submodule F (V × V)
  rightEnd : Submodule F V

/-- The equations of `⊢ w ⊣` have a solution in which the given scalar is `1`. Here `ξ i` is the vector that stands
after the first `i` letters. -/
def LinearSystem.Solvable {F V : Type} [Field F] [AddCommGroup V] [Module F V] (S : LinearSystem F α V) (w : List α) :
    Prop :=
  ∃ ξ : ℕ → V,
    (1, ξ 0) ∈ S.leftEnd ∧ (∀ i (_ : i < w.length), (ξ i, ξ (i + 1)) ∈ S.letter w[i]) ∧ ξ w.length ∈ S.rightEnd

/-- The field with two elements. -/
abbrev 𝔽₂ := ZMod 2

end TwoWayAutomata
