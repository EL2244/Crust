import OneHardCode.Rules.Draws

/-! # Experiments whose draws depend on earlier ones

The tactic `rearrange` proves that two experiments differ only in the order of their draws. Unlike `reorder`, it can move a draw
past draws whose laws depend on each other. -/

namespace OneHardCode.Hinting

variable {A B X : Type} {μ : Law A} {β : Law B}

theorem always_bind {f : A → Law B} {P : B → Prop} (h : ∀ a ∈ μ.support, ∀ b ∈ (f a).support, P b) :
    ∀ b ∈ (μ.bind f).support, P b := fun b mem => let ⟨a, ha, hb⟩ := Law.mem_support_bind.1 mem; h a ha b hb

theorem always_map {f : A → B} {P : B → Prop} (h : ∀ a ∈ μ.support, P (f a)) : ∀ b ∈ (μ.map f).support, P b :=
  fun _ mem => let ⟨a, ha, eq⟩ := Law.mem_support_map.1 mem; eq ▸ h a ha

/-- A uniform draw may be shifted by a constant. -/
theorem bind_shift [AddCommGroup A] [Finite A] (c : A) (f : A → Law X) : ((unif A).bind fun x => f (x + c)) = (unif A).bind f :=
  congrArg (·.bind f) (law_add_right c)

theorem pull_here {f : A → Law X} : μ.bind f = μ.bind f := rfl

theorem pull_step {F : B → Law X} {f : B → A → Law X} (h : ∀ b, F b = μ.bind (f b)) :
    β.bind F = μ.bind fun a => β.bind fun b => f b a := (β.bind_congr h).trans (Law.bind_comm _ _ _)

theorem pull_then {ν : Law X} {f g : A → Law X} (h : ν = μ.bind f) (rest : ∀ a, f a = g a) : ν = μ.bind g :=
  h.trans (μ.bind_congr rest)

/-- Brings a draw to the front. -/
scoped syntax "pull_draw" : tactic
macro_rules | `(tactic| pull_draw) => `(tactic| with_reducible first | exact pull_here | (apply pull_step; intro _; pull_draw))

/-- Brings the draws of the left side into the order of the right side. -/
scoped syntax "pull_draws" : tactic
macro_rules | `(tactic| pull_draws) => `(tactic| first
  | ((with_reducible refine congrArg Law.pure ?_); exact rfl)
  | ((with_reducible apply pull_then); pull_draw; intro _; pull_draws))

/-- Proves that two experiments differ only in the order of their draws. -/
scoped macro "rearrange" : tactic => `(tactic| draws <;> pull_draws)

/-- Moves maps inside the draws. -/
scoped macro "flatten" : tactic =>
  `(tactic| simp -eta -failIfUnchanged only [Law.bind_bind, Law.bind_map, Law.map_bind, Law.map_map])

example (ν : A → Law ℕ) (f : A → ℕ → B → X) :
    (μ.bind fun a => (ν a).bind fun n => β.map (f a n)) = β.bind fun b => μ.bind fun a => (ν a).map fun n => f a n b := by
  rearrange

end OneHardCode.Hinting
