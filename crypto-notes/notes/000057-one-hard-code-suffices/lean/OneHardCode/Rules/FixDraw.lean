import OneHardCode.Rules.Draws

/-!
# Fixing one draw

Two experiments that both draw from `μ` are equal if they are equal for each outcome of that draw. The term `each% μ h` finds the
draw on both sides, wherever it stands, and applies `h : ∀ a ∈ μ.support, …`.
-/

namespace OneHardCode

namespace Draws
variable {A B C : Type} {μ : Law A} {X : Law B} {Y : Law C} {f : A → Law B}

theorem each (μ : Law A) {X' : Law B} {g : A → Law B} (left : X = μ.bind f) (right : X' = μ.bind g) (h : ∀ a ∈ μ.support, f a = g a) :
    X = X' := left.trans ((μ.bind_congr_support h).trans right.symm)
theorem here : μ = μ.bind fun a => Law.pure a := rfl
theorem in_head {k : B → Law C} (h : X = μ.bind f) : X.bind k = μ.bind fun a => (f a).bind k := h ▸ rfl
theorem in_tail {k : C → Law B} {g : C → A → Law B} (h : ∀ c, k c = μ.bind (g c)) :
    Y.bind k = μ.bind fun a => Y.bind fun c => g c a :=
  (Y.bind_congr h).trans (Law.bind_comm _ _ _)
theorem in_map {k : B → C} (h : X = μ.bind f) : X.map k = μ.bind fun a => (f a).map k := h ▸ rfl
theorem in_law [Finite B] [Nonempty B] {k : B → C} (h : unif B = μ.bind f) : law k = μ.bind fun a => (f a).map k := in_map h
theorem in_left (h : X = μ.bind f) : X.prod Y = μ.bind fun a => (f a).prod Y := h ▸ rfl
theorem in_right (h : X = μ.bind f) : Y.prod X = μ.bind fun a => Y.prod (f a) := h ▸ (Law.bind_prod_right _ _ _).symm
theorem pure_prod (a : A) : (Law.pure a).prod Y = Y.map fun c => (a, c) := rfl
theorem prod_pure (a : A) : Y.prod (Law.pure a) = Y.map fun c => (c, a) := rfl

end Draws

/-- Solves `X = μ.bind ?f`. -/
scoped syntax "find_draw" : tactic
macro_rules | `(tactic| find_draw) => `(tactic| first
  | exact Draws.here | (apply Draws.in_head; find_draw) | (apply Draws.in_tail; intro _; find_draw) | (apply Draws.in_map; find_draw)
  | (apply Draws.in_law; find_draw) | (apply Draws.in_left; find_draw) | (apply Draws.in_right; find_draw) | fail "the draw was not found")

open Lean Meta Elab in
/-- Proves that two experiments are equal, from a proof for each outcome of a common draw. -/
scoped elab "each% " μ:term:max h:term : term <= goal => do
  if (← instantiateMVars goal).hasExprMVar then Term.tryPostpone
  let proof ← mkFreshExprSyntheticOpaqueMVar goal
  let rest ← Term.withoutErrToSorry <| Tactic.run proof.mvarId! <| Tactic.withoutRecover <| Tactic.evalTactic (← `(tactic|
    (apply Draws.each $μ; (with_reducible find_draw); (with_reducible find_draw)
     try simp -eta only [Law.pure_bind, Law.map_pure, law_map, Law.map_map, Law.bind_map, Law.map_bind, Law.bind_bind, law_bind,
       Law.bind_pure_comp, unif_map, Draws.pure_prod, Draws.prod_pure, Law.bind_const])))
  for g in rest do
    g.assign (← Term.elabTermEnsuringType h (← Core.betaReduce (← instantiateMVars (← g.getType))))
  return proof

example (μ ν : Law ℕ) (f g : ℕ → ℕ → Bool → ℕ) (h : ∀ a b c, f a b c + 1 = g a b c) :
    ((μ.prod ν).bind fun p => law (f p.1 p.2)).map (· + 1) = ν.bind fun b => μ.bind fun a => law (g a b) := by
  refine each% ν fun b _ => each% μ fun a _ => law_congr fun c => ?_
  exact h a b c

end OneHardCode
