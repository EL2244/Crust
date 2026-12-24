import Shared.Probability.Definitions

/-!
# Ideal models

In an ideal model computation is free, and only queries to an oracle are counted. An oracle is a function `Q → R` that is
drawn at random before the experiment starts. Two oracles `f` and `g` are given together as `Sum.map f g`.

An attacker gains nothing from coins, since the best ones can be fixed. Where coins matter, a randomized algorithm is a
`Law (QueryAlg Q R α)`.
-/

noncomputable section
namespace Cryptography

/-- A deterministic algorithm with an oracle from `Q` to `R`. It either returns a value, or asks a query and goes on in a
way that depends on the answer. -/
inductive QueryAlg (Q R α : Type) : Type
  | ret (a : α)
  | ask (q : Q) (k : R → QueryAlg Q R α)

variable {Q R X α β : Type}

namespace QueryAlg

/-- The output when the oracle is `O`. -/
def run (O : Q → R) : QueryAlg Q R α → α
  | ret a => a
  | ask q k => (k (O q)).run O

/-- The queries that are asked when the oracle is `O`, in order. -/
def asked (O : Q → R) : QueryAlg Q R α → List Q
  | ret _ => []
  | ask q k => q :: (k (O q)).asked O

/-- The algorithm asks at most `n` queries, whatever the answers are. A repeated query counts again. -/
def AtMost : QueryAlg Q R α → ℕ → Prop
  | ret _, _ => True
  | ask _ _, 0 => False
  | ask _ k, n + 1 => ∀ r, (k r).AtMost n

/-- If the query `q` costs `cost q`, then the algorithm spends at most `n`, whatever the answers are. With costs 0 and 1
this counts the queries of one kind. Queries of cost 0 are not limited. -/
def CostsAtMost (cost : Q → ℕ) : QueryAlg Q R α → ℕ → Prop
  | ret _, _ => True
  | ask q k, n => cost q ≤ n ∧ ∀ r, (k r).CostsAtMost cost (n - cost q)

/-- Run one algorithm, and then another that depends on its output. -/
protected def bind : QueryAlg Q R α → (α → QueryAlg Q R β) → QueryAlg Q R β
  | ret a, f => f a
  | ask q k, f => ask q fun r => (k r).bind f

instance : Monad (QueryAlg Q R) where
  pure := ret
  bind := QueryAlg.bind

/-- Ask one query and return its answer. -/
def query (q : Q) : QueryAlg Q R R := ask q ret

/-- The advantage of `D` in telling an oracle drawn from `μ` from one drawn from `ν`. -/
def advantage (D : QueryAlg Q R Bool) (μ ν : Law (Q → R)) : ℝ := |μ.pr (D.run · = true) - ν.pr (D.run · = true)|

end QueryAlg

/-- No algorithm with `q` adaptive queries tells the two oracles apart with advantage above `ε`. -/
def QueryIndist (q : ℕ) (ε : ℝ) (μ ν : Law (Q → R)) : Prop :=
  ∀ D : QueryAlg Q R Bool, D.AtMost q → D.advantage μ ν ≤ ε

/-! ## The standard oracles -/

/-- A uniformly random function between finite sets. -/
abbrev randomOracle (Q R : Type) [Finite Q] [Finite R] [Nonempty R] : Law (Q → R) := unif (Q → R)

/-- The oracle that answers `(true, x)` with `π x`, and `(false, y)` with `π⁻¹ y`. `Shared.Quantum.bothWays` names the
directions the other way round. -/
def bothWays (π : Equiv.Perm X) (q : Bool × X) : X := if q.1 then π q.2 else π.symm q.2

/-- A uniformly random permutation that can be queried in both directions. -/
def idealPermutation (X : Type) [Finite X] : Law (Bool × X → X) := law (bothWays (X := X))

/-- An independent ideal permutation for every key. -/
def idealCipher (K X : Type) [Finite K] [Finite X] : Law (K × Bool × X → X) :=
  law fun (E : K → Equiv.Perm X) q => bothWays (E q.1) q.2

end Cryptography
