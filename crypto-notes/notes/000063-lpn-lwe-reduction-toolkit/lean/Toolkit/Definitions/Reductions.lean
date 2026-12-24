import Toolkit.Definitions.Programs
/-!
# Reductions

A reduction is a fixed list of programs that see the solver only by calling it (Definition 3.2).
-/
namespace Toolkit
open Cryptography
variable (B : Operations) {X Y X' Y' : Type} [Layout X] [Layout Y] [Layout X'] [Layout Y']

/-- `Calls B W k c`: the oracle program `W` calls the solver `D` at most `k` times, and takes at most `c` further steps. -/
inductive Calls : {S : Type} → [Layout S] → ((X → Law Y) → S → Law Y') → ℕ → ℕ → Prop
  /-- Compute the result without a call. -/
  | done {S} [Layout S] {f : S → Law Y'} {k c} : Program B f c → Calls (fun _ => f) k c
  /-- Compute a query and a state, call the solver, and go on from the state and its answer. -/
  | call {S S'} [Layout S] [Layout S'] {ask : S → Law (S' × X)} {rest : (X → Law Y) → S' × Y → Law Y'} {k c d} :
      Program B ask c → Calls rest k d →
      Calls (fun D input => do
        let (state, query) ← ask input
        let answer ← D query
        rest D (state, answer)) (k + 1) (c + d)

/-- The source reduces to the target. There are oracle programs `W i`, which do not depend on the solver. If none of them
has advantage above `ε` on the source when it calls `D`, then `D` has advantage at most `bound ε` on the target.
Unless a statement says otherwise, there is one program and it makes one call.
A problem is given by its advantage function, such as `(LWE n m q ψ).adv`. -/
def Reduces (source : (X' → Law Y') → ℝ) (target : (X → Law Y) → ℝ) (programs calls : ℕ := 1) (steps : ℕ)
    (bound : ℝ → ℝ) : Prop :=
  ∃ W : Fin programs → (X → Law Y) → X' → Law Y',
    (∀ i, Calls B (W i) calls steps) ∧ ∀ D ε, (∀ i, source (W i D) ≤ ε) → target D ≤ bound ε

/-- The source reduces to the target "for decision and for search", with one program and one call. -/
structure ReducesBoth {R m n m' n' : Type} [Ring R] [Finite R] [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (source : NoisyEquations R m n) (target : NoisyEquations R m' n') (steps : ℕ) (bound : ℝ → ℝ) : Prop where
  decision : Reduces B source.decision.adv target.decision.adv (steps := steps) (bound := bound)
  search : Reduces B source.search.adv target.search.adv (steps := steps) (bound := bound)

/-- Several decision problems together reduce to the target. Each program makes one call and is for one of the sources,
and `ε i` bounds the advantage on the `i`th source. -/
def ReducesFrom {ι : Type} {U : ι → Type} [∀ i, Layout (U i)] (sources : ∀ i, (U i → Law Bool) → ℝ)
    (target : (X → Law Y) → ℝ) (programs steps : ℕ) (bound : (ι → ℝ) → ℝ) : Prop :=
  ∃ (which : Fin programs → ι) (W : ∀ j, (X → Law Y) → U (which j) → Law Bool),
    (∀ j, Calls B (W j) 1 steps) ∧ ∀ D ε, (∀ j, sources (which j) (W j D) ≤ ε (which j)) → target D ≤ bound ε

end Toolkit
