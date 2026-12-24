import OneHardCode.Rules.Tactics
import Shared.Probability.Basic

/-!
# Comparing experiments

Two tools show that two experiments have the same law: independent draws can be made in any order (`reorder`), and an affine map
that is onto keeps the uniform law (`law_onto`).
-/

namespace OneHardCode

namespace Draws
variable {A B C D E F G X : Type} {μ : Law A} {β : Law B} {γ : Law C} {δ : Law D} {η : Law E} {φ : Law F} {ψ : Law G} {g : A → Law X}

theorem second {f : B → A → Law X} (h : ∀ a, (β.bind fun b => f b a) = g a) :
    (β.bind fun b => μ.bind fun a => f b a) = μ.bind g := (Law.bind_comm _ _ _).trans (μ.bind_congr h)
theorem third {f : B → C → A → Law X} (h : ∀ a, (β.bind fun b => γ.bind fun c => f b c a) = g a) :
    (β.bind fun b => γ.bind fun c => μ.bind fun a => f b c a) = μ.bind g :=
  (β.bind_congr fun _ => second fun _ => rfl).trans (second h)
theorem fourth {f : B → C → D → A → Law X} (h : ∀ a, (β.bind fun b => γ.bind fun c => δ.bind fun d => f b c d a) = g a) :
    (β.bind fun b => γ.bind fun c => δ.bind fun d => μ.bind fun a => f b c d a) = μ.bind g :=
  (β.bind_congr fun _ => third fun _ => rfl).trans (second h)
theorem fifth {f : B → C → D → E → A → Law X}
    (h : ∀ a, (β.bind fun b => γ.bind fun c => δ.bind fun d => η.bind fun e => f b c d e a) = g a) :
    (β.bind fun b => γ.bind fun c => δ.bind fun d => η.bind fun e => μ.bind fun a => f b c d e a) = μ.bind g :=
  (β.bind_congr fun _ => fourth fun _ => rfl).trans (second h)
theorem sixth {f : B → C → D → E → F → A → Law X}
    (h : ∀ a, (β.bind fun b => γ.bind fun c => δ.bind fun d => η.bind fun e => φ.bind fun x => f b c d e x a) = g a) :
    (β.bind fun b => γ.bind fun c => δ.bind fun d => η.bind fun e => φ.bind fun x => μ.bind fun a => f b c d e x a) = μ.bind g :=
  (β.bind_congr fun _ => fifth fun _ => rfl).trans (second h)
theorem seventh {f : B → C → D → E → F → G → A → Law X}
    (h : ∀ a, (β.bind fun b => γ.bind fun c => δ.bind fun d => η.bind fun e => φ.bind fun x => ψ.bind fun y => f b c d e x y a) = g a) :
    (β.bind fun b => γ.bind fun c => δ.bind fun d => η.bind fun e => φ.bind fun x => ψ.bind fun y => μ.bind fun a => f b c d e x y a) =
      μ.bind g :=
  (β.bind_congr fun _ => sixth fun _ => rfl).trans (second h)

end Draws

/-- Writes a law as a sequence of draws, followed by an outcome. -/
scoped macro "draws" : tactic =>
  `(tactic| simp -eta only [law, Law.map, Law.prod, unif_prod, Law.bind_bind, Law.pure_bind, Law.bind_const])

/-- Matches the draws of two experiments, in any order, and compares the outcomes by the given tactic. -/
scoped syntax "match_draws " tacticSeq : tactic
macro_rules | `(tactic| match_draws $t) => `(tactic| first
  | ((with_reducible refine congrArg Law.pure ?_); ($t); done)
  | ((with_reducible refine Law.bind_congr _ fun _ => ?_); match_draws $t)
  | ((with_reducible refine Draws.second fun _ => ?_); match_draws $t)
  | ((with_reducible refine Draws.third fun _ => ?_); match_draws $t)
  | ((with_reducible refine Draws.fourth fun _ => ?_); match_draws $t)
  | ((with_reducible refine Draws.fifth fun _ => ?_); match_draws $t)
  | ((with_reducible refine Draws.sixth fun _ => ?_); match_draws $t)
  | ((with_reducible refine Draws.seventh fun _ => ?_); match_draws $t)
  | fail "the draws do not match")

/-- Proves that two experiments differ only in the order of their independent draws. -/
scoped syntax "reorder" (" using " tacticSeq)? : tactic
macro_rules
  | `(tactic| reorder using $t) => `(tactic| draws <;> match_draws $t)
  | `(tactic| reorder) => `(tactic| draws <;> match_draws rfl)

example (μ ν : Law ℕ) (f : ℕ → ℕ → Bool → Bool → Fin 3 → ℕ) :
    ((μ.prod ν).bind fun a => law fun p : Bool × Fin 3 × Bool × Fin 2 => f a.1 a.2 p.1 p.2.2.1 p.2.1) =
      (unif (Fin 3 × Bool)).bind fun p => ((ν.prod (unif Bool)).prod μ).map fun a => f a.2 a.1.1 a.1.2 p.2 p.1 := by reorder

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y]

/-- An affine map that is onto keeps the uniform law. -/
theorem law_onto {f : X → Y} (onto : Function.Surjective f) (h : Affine f := by affine) : law f = unif Y := by
  obtain ⟨ℓ, c, h⟩ := h
  obtain rfl := funext h
  exact (law_comp (law_of_surjective ℓ fun y => (onto (y + c)).imp fun _ => add_right_cancel) (· + c)).trans (law_add_right c)

/-- A one-time pad. -/
theorem law_shift (c : X) (f : X → Z) : (law fun x => f (x + c)) = law f := law_comp (law_add_right c) f

end OneHardCode
