import ThresholdCircuits.Explicit.Composition
import ThresholdCircuits.Explicit.Crossing

/-!
# Explicit reductions obey the rules

So all of the geometry applies to them. Once a term has failed, we leave it as it is.
-/

noncomputable section

namespace ThresholdCircuits

variable {V : Type} {σ : Load V}

theorem Achieves.refl {B : Set (Load V × ℕ)} (h : (σ, 0) ∈ B) : Achieves σ B :=
  (Achieves.pad le_rfl).mono fun _ e => e ▸ h

/-- Other wires can stand by. -/
theorem Achieves.add {B B' : Set (Load V × ℕ)} (h : Achieves σ B) (τ : Load V) (hB : ∀ o ∈ B, (τ + o.1, o.2) ∈ B') :
    Achieves (σ + τ) B' :=
  .step (f := 0) (.refl (.inl rfl)) h (by simpa only [zero_add] using hB)

/-- `σ` reduces to `B` if there are explicit schemes in which every term fails or has a load in `B`. -/
def explicit (identity : CrossingIdentity) : System where
  Reduces σ B := Achieves σ {o | o.2 = 0 → o.1 ∈ B}
  finite := fun ⟨S, B₀, sub, h⟩ => ⟨{β | (β, 0) ∈ B₀}, fun _ hβ => sub _ hβ rfl,
    (B₀.finite_toSet.image Prod.fst).subset fun _ hβ => ⟨_, hβ, rfl⟩, S, B₀, by rintro ⟨_, _⟩ ho rfl; exact ho, h⟩
  pad le mem := (Achieves.pad le).mono (by rintro _ rfl _; exact mem)
  add τ h := h.add τ fun o ho e => ⟨o.1, ho e, add_comm _ _⟩
  trans h h' := h.trans fun o ho => by
    by_cases e : o.2 = 0
    · simpa [e] using h' _ (ho e)
    · exact .refl fun h => absurd h e
  push π h hB := h.push π fun o ho => by
    by_cases e : o.2 = 0
    · exact (hB _ (ho e)).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨π, fun _ _ => ⟨rfl, rfl⟩, fun h => absurd h e⟩
  loop u := (Achieves.loop u).mono (by rintro _ rfl _; rfl)
  subdivide u v w := (Achieves.subdivide u v w).mono (by rintro _ rfl _; rfl)
  crossing n₁ n₂ a b c d o o' w w' _ hB := (Achieves.crossing identity n₁ n₂ a b c d o o' w w' hB).mono fun _ h _ => h

end ThresholdCircuits
