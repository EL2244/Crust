import OneHardCode.Rules.Draws

/-! # Experiments as nested draws -/

namespace OneHardCode.Planting

/-- Writes a law as nested draws, the last of which is a `map`. Unlike `draws`, it does not split uniform pairs. -/
scoped macro "nest" : tactic =>
  `(tactic| try simp -eta only [law, Law.prod, Law.map_map, Law.bind_map, Law.map_bind, Law.bind_bind])

/-- An additive map that is onto keeps the uniform law. -/
theorem law_additive {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y] (f : X → Y)
    (onto : Function.Surjective f) (additive : ∀ x y, f (x + y) = f x + f y := by intros; rfl) : law f = unif Y :=
  law_of_surjective (.mk' f additive) onto

end OneHardCode.Planting
