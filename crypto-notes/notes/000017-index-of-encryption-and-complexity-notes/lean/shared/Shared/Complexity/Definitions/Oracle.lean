import Shared.Complexity.Definitions.PolyTime

/-!
# Polynomial time with an oracle

An algorithm with an oracle is described by what it asks next and what it finally outputs, as functions of its input
and of the answers so far. A machine with a query tape has this form, since it can be run again from the start on the
recorded answers, provided that the codes of questions and outputs can be recognized in polynomial time, as for strings:
an algorithm must ask and output well-formed values whatever the answers are. The algorithm does not depend on the oracle, so one algorithm can be required to work with many
oracles, for instance with all that solve a promise problem.
-/

noncomputable section

namespace Complexity

/-- A deterministic algorithm with inputs in `α`, questions in `Q`, answers in `A` and outputs in `β`. -/
structure OracleAlgorithm (α Q A β : Type) where
  /-- The number of questions. -/
  rounds : α → ℕ
  /-- The next question, given the answers so far. -/
  query : α → List A → Q
  /-- The output, given all the answers. -/
  output : α → List A → β

namespace OracleAlgorithm

variable {α Q A β : Type}

/-- The answers of the oracle `O` to the first `k` questions on the input `x`. -/
def answers (M : OracleAlgorithm α Q A β) (O : Q → A) (x : α) : ℕ → List A
  | 0 => []
  | k + 1 => M.answers O x k ++ [O (M.query x (M.answers O x k))]

/-- The output on the input `x`, with the oracle `O`. -/
def run (M : OracleAlgorithm α Q A β) (O : Q → A) (x : α) : β := M.output x (M.answers O x (M.rounds x))

/-- The algorithm takes time polynomial in the lengths of its input and of the answers. The number of questions is
written in unary, so it is polynomial in the length of the input, and so is the length of each question. Long answers
give the algorithm more time; `PolyTimeWith` bounds them. -/
structure IsPolyTime [Coded α] [Coded Q] [Coded A] [Coded β] (M : OracleAlgorithm α Q A β) : Prop where
  rounds : PolyTime M.rounds
  query : PolyTime fun p : α × List A => M.query p.1 p.2
  output : PolyTime fun p : α × List A => M.output p.1 p.2
  short : ∃ c : ℕ, ∀ x l, l.length < M.rounds x → codeLength (M.query x l) ≤ (codeLength x + 1) ^ c

end OracleAlgorithm

variable {α Q A β : Type} [Coded α] [Coded Q] [Coded A] [Coded β]

/-- `f` can be computed in polynomial time with the oracle `O`. The answers that the algorithm gets must be short,
since it has to read them. -/
def PolyTimeWith (O : Q → A) (f : α → β) : Prop := ∃ M : OracleAlgorithm α Q A β, M.IsPolyTime ∧ M.run O = f ∧
  ∃ c : ℕ, ∀ x, codeLength (M.answers O x (M.rounds x)) ≤ (codeLength x + 1) ^ c

open Classical in
/-- A Turing reduction in polynomial time: `S` can be decided with an oracle for `T`. -/
def CookReduces (S : Set α) (T : Set Q) : Prop := PolyTimeWith (fun q => decide (q ∈ T)) fun a => decide (a ∈ S)

end Complexity
