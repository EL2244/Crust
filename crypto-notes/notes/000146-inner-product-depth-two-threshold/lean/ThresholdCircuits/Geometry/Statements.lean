import ThresholdCircuits.Reductions.System

/-!
# What the geometry supplies

Three kinds of reduction. Every system has the first. A system that shortens some load in the plane has the others too.
The last statement says what repeated uncrossing achieves.
-/

noncomputable section

namespace ThresholdCircuits.System

open Finset

variable (S : System)

/-- **Inner nodes can be removed.** Take enough copies of a load in the plane, glued together at the points of `P`. They
reduce to loads that can be moved onto `P` with hardly any gain in length. -/
def RemovesInnerNodes : Prop :=
  ∀ (P : Finset Plane) (y : Load Plane), P.Nonempty → ∀ ε > (0 : ℝ),
    ∃ r ≥ 1, ∃ (V : Type) (ι : Plane → V) (copy : Fin r → Plane → V), (∀ i, ∀ p ∈ P, copy i p = ι p) ∧
      S.Reduces (∑ i, ThresholdCircuits.push (copy i) y) {β | ∃ π : V → Plane, (∀ p ∈ P, π (ι p) = p) ∧ (∀ v, π v ∈ P) ∧
        len dist (ThresholdCircuits.push π β) ≤ r * (len dist y + ε)}

/-- The loads that may replace two crossing wires of `w` bits: the sides of the quadrilateral, and `ε w` extra wires. -/
def _root_.ThresholdCircuits.uncrossed (ε : ℝ) (w : ℕ) : Set (Load (Fin 4)) :=
  {β | ∃ j ≤ w, ∃ extra : Load (Fin 4), extra.card ≤ ε * w ∧
    β = j • {(0, 1), (2, 3)} + (w - j) • {(0, 3), (1, 2)} + extra}

/-- **Two wires can be uncrossed,** apart from a few extra bits. -/
def Uncrosses : Prop := ∀ ε > (0 : ℝ), ∃ r ≥ 1, S.Reduces (r • {(0, 2), (1, 3)}) (uncrossed ε r)

/-- A Poincaré inequality for the graph on `Γ` with the edges `(a, step g a)`. -/
def _root_.ThresholdCircuits.Poincare {Γ Gen : Type} [Fintype Γ] [Fintype Gen] (step : Gen → Γ → Γ) (C₀ : ℕ) : Prop :=
  ∀ f : Γ → ℝ, ∑ a, ∑ b, (f a - f b) ^ 2 ≤ C₀ * Fintype.card Γ * ∑ g, ∑ a, (f a - f (step g a)) ^ 2

/-- **Every load can be rerouted** onto the edges of a graph with a Poincaré inequality, with control in `ℓ₂`. -/
def Reroutes : Prop :=
  ∃ C : ℕ, ∀ (Γ Gen : Type) [Fintype Γ] [Fintype Gen] (step : Gen → Γ → Γ) (C₀ : ℕ), Poincare step C₀ →
    ∀ y : Γ → Γ → ℕ, ∃ r ≥ 1, S.Reduces (r • ∑ a, ∑ b, y a b • {(a, b)})
      {β | ∃ n : Gen → Γ → ℕ, β = ∑ g, ∑ a, n g a • {(a, step g a)} ∧
        ∑ g, ∑ a, n g a ^ 2 ≤ r ^ 2 * (C * C₀ * Fintype.card Γ * ∑ a, ∑ b, y a b ^ 2 + 1)}

end ThresholdCircuits.System

namespace ThresholdCircuits

variable {V : Type} [DecidableEq V]

/-- The number of wire ends at `v`. -/
def degree (y : Load V) (v : V) : ℕ := y.countP (·.1 = v) + y.countP (·.2 = v)

/-- The points can be lined up so that at most `k` wires cross each gap. -/
def IsThin (k : ℕ) (y : Load V) : Prop :=
  ∃ order : V → ℕ, order.Injective ∧ ∀ t, y.countP (fun e => ¬(order e.1 < t ↔ order e.2 < t)) ≤ k

/-- By uncrossing `w` bits at a time, whatever the outcomes, the player reaches a load that is `k`-thin, and the degrees
never exceed `Δ`. -/
inductive CanThin (ε : ℝ) (w Δ k : ℕ) : Load V → Prop
  | done {y : Load V} : (∀ v, degree y v ≤ Δ) → IsThin k y → CanThin ε w Δ k y
  | flip (τ : Load V) (u v : V) : CanThin ε w Δ k (τ + {(v, u)}) → CanThin ε w Δ k (τ + {(u, v)})
  | step (τ : Load V) (π : Fin 4 → V) : (∀ v, degree (τ + push π (w • {(0, 2), (1, 3)})) v ≤ Δ) →
    (∀ β ∈ uncrossed ε w, CanThin ε w Δ k (τ + push π β)) → CanThin ε w Δ k (τ + push π (w • {(0, 2), (1, 3)}))

/-- **Uncrossing makes every load thin.** If the degrees are at most `d`, then `O(d log |V|)` wires cross each gap. -/
def UncrossingMakesThin : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (σ : Load V) (d : ℕ), (∀ v, degree σ v ≤ d) →
    ∃ ε > (0 : ℝ), ∀ w ≥ 1, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      CanThin ε w (C * r * d) (r * (C * d * (Nat.log 2 (Fintype.card V) + 1))) (r • σ)

end ThresholdCircuits
