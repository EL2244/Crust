import RandomWiring.Definitions.Network

/-!
# Paths through the network

The plaintext is at the bottom, and a path is named by the inputs that it takes on the way down. All rounds have the
same wiring, so a wire is given by its position alone, and two wires by their positions and the number of levels between
them.
-/

namespace RandomWiring.Wiring

variable {a h : ℕ} (W : Wiring a h)

/-- The wire `v · ω`, which is reached from `v` by going down through the inputs listed in `ω`. -/
def down (v : Position a h) (ω : List (Fin a)) : Position a h := ω.foldl (fun v j => W (v.1, j)) v

/-- A path leads from `u` to the wire `v` that lies `t` levels higher. -/
def Below (t : ℕ) (u v : Position a h) : Prop := ∃ ω, ω.length = t ∧ W.down v ω = u

/-- Exactly one path leads from `u` to the wire `v` that lies `t` levels higher. -/
def OnePath (t : ℕ) (u v : Position a h) : Prop := ∃! ω, ω.length = t ∧ W.down v ω = u

/-- The wire `u` is a *control* of `v`: exactly one path leads from it to the set `U`, which lies `t` levels higher, and
this path ends at `v`. -/
def IsControl (t : ℕ) (U : Finset (Position a h)) (u v : Position a h) : Prop :=
  W.OnePath t u v ∧ ∀ v' ∈ U, W.Below t u v' → v' = v

@[simp] theorem down_nil (v : Position a h) : W.down v [] = v := rfl

@[simp] theorem down_cons (v : Position a h) (j : Fin a) (ω : List (Fin a)) :
    W.down v (j :: ω) = W.down (W (v.1, j)) ω := rfl

theorem down_append (v : Position a h) (ω ω' : List (Fin a)) : W.down v (ω ++ ω') = W.down (W.down v ω) ω' :=
  List.foldl_append

/-- The outputs of a node have the same wires below them. -/
theorem down_congr_column {v v' : Position a h} (same : v.1 = v'.1) {ω : List (Fin a)} (nonempty : ω ≠ []) :
    W.down v ω = W.down v' ω := by
  cases ω with
  | nil => exact absurd rfl nonempty
  | cons j ω => rw [down_cons, down_cons, same]

theorem below_down (v : Position a h) (ω : List (Fin a)) : W.Below ω.length (W.down v ω) v := ⟨ω, rfl, rfl⟩

variable {W} {s t : ℕ} {u v w : Position a h}

theorem Below.trans (lower : W.Below s u v) (upper : W.Below t v w) : W.Below (t + s) u w := by
  obtain ⟨ω, rfl, rfl⟩ := lower
  obtain ⟨ω', rfl, rfl⟩ := upper
  exact ⟨ω' ++ ω, List.length_append, W.down_append ..⟩

theorem Below.of_same_column (below : W.Below t u v) (t_pos : 0 < t) (same : w.1 = v.1) : W.Below t u w := by
  obtain ⟨ω, rfl, rfl⟩ := below
  exact ⟨ω, rfl, W.down_congr_column same (List.ne_nil_of_length_pos t_pos)⟩

theorem OnePath.below (one : W.OnePath t u v) : W.Below t u v := one.exists

end RandomWiring.Wiring
