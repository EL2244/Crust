import Shared.Cryptography.Definitions.Queries

/-!
# Inverting a function with advice

An inverter studies the whole table of a function `f` from `M` points to `N` values, and keeps `S` bits of advice. Later
it is given `f x` and must find a preimage with `T` queries to `f`. Its computation is free. This is Definition 1.1.

Two notions come from the shared library. A `Law α` is a probability distribution on `α` with finite support, the same
thing as a finitely supported `PMF α`. A `QueryAlg Q R α` is a decision tree with queries in `Q`, answers in `R` and an
output in `α`.
-/

noncomputable section
namespace FunctionInversion
open Cryptography

/-- A deterministic `(S, T)`-inverter for functions from `M` points to `N` values.

A randomized inverter is a `Law (Inverter M N S T)`, so its advice and its search share the same coins. Finite support
is no restriction, since there are only finitely many deterministic inverters. -/
structure Inverter (M N S T : ℕ) where
  /-- The advice is an arbitrary function of the table. -/
  advice : (Fin M → Fin N) → (Fin S → Bool)
  /-- The search knows the advice and the challenge, and learns more only by its adaptive queries. -/
  search : (Fin S → Bool) → Fin N → QueryAlg (Fin M) (Fin N) (Fin M)
  /-- It makes at most `T` queries. -/
  queries : ∀ advice challenge, (search advice challenge).AtMost T

variable {M N S T : ℕ}

/-- The point that the inverter outputs when the function is `f` and the challenge is `y`. -/
def Inverter.output (A : Inverter M N S T) (f : Fin M → Fin N) (y : Fin N) : Fin M :=
  (A.search (A.advice f) y).run f

/-- The probability that a randomized inverter outputs a preimage of `f x`, where the coins, a function `f` drawn from
`F` and a uniform point `x` are independent. -/
def success [NeZero M] (𝒜 : Law (Inverter M N S T)) (F : Law (Fin M → Fin N)) : ℝ :=
  (𝒜.prod (F.prod (unif (Fin M)))).pr fun (A, f, x) => f (A.output f (f x)) = f x

/-- A uniformly random function. -/
def randomFunction (M N : ℕ) [NeZero N] : Law (Fin M → Fin N) := unif (Fin M → Fin N)

/-- A uniformly random permutation. It is given as a function, so its inverse cannot be queried. -/
def randomPermutation (N : ℕ) : Law (Fin N → Fin N) := (unif (Equiv.Perm (Fin N))).map fun π => ⇑π

/-- The inverter finds every preimage of every permutation. -/
def Inverter.InvertsEveryPermutation (A : Inverter N N S T) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) (x : Fin N), A.output π (π x) = x

end FunctionInversion
