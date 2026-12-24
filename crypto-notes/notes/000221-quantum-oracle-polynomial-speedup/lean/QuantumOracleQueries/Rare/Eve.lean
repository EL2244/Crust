import QuantumOracleQueries.Fakes.Attacks

/-!
# Eve's strategy

In each round Eve looks for a heavy position and reads it. Then she runs the attack on one last fake. She never checks whether
heavy positions remain: once none is left, further reads do no harm. So she need not find a heavy position reliably, and it
is enough that the expected weight of her choice is half the threshold.

Her error is `ε = 1 / E`, and she fails on a fraction of the oracles that is proportional to `2⁻ᵏ`.
-/

noncomputable section
namespace QuantumOracleQueries

/-- A position is heavy if its weight exceeds `β = ε⁶ / (2³¹ T⁶ k²)`. This is `1 / β`. -/
def inverseThreshold (T E k : ℕ) : ℕ := 2 ^ 31 * T ^ 6 * k ^ 2 * E ^ 6

theorem inverseThreshold_pos {T E k : ℕ} (hT : 0 < T) (hE : 0 < E) (hk : 0 < k) : 0 < inverseThreshold T E k := by
  unfold inverseThreshold
  positivity

/-- If some position has weight above `β`, then a position drawn from `choice` has expected weight at least `β / 2`. -/
def FindsHeavy {X : Type} (β : ℝ) (weight : X → ℝ) (choice : Law X) : Prop :=
  (∃ i, β < weight i) → β / 2 ≤ choice.ex weight

/-- `B` follows Eve's strategy against the attack `A`. -/
structure IsEve {X Y Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (A : Attack X Y Out) (E k : ℕ)
    (B : ClassicalQueryAlgorithm X Y Out) : Prop where
  /-- She reads `4 k / β` positions. -/
  queries : B.queries = k * (4 * inverseThreshold A.queries E k)
  /-- Each time, she looks for a heavy one. -/
  next : ∀ ρ, FindsHeavy (1 / inverseThreshold A.queries E k) (A.weight ρ) (B.next ρ)
  /-- Then she answers nearly as the attack would on a fake. -/
  output : ∀ ρ, Close (1 / (8 * E)) (B.output ρ) (A.fakeRun ρ)

/-- Against `T` quantum queries, Eve makes `O(T⁶ k³ / ε⁶)` classical ones. -/
theorem IsEve.queries_le {X Y Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] {A : Attack X Y Out} {T E k : ℕ}
    {B : ClassicalQueryAlgorithm X Y Out} (eve : IsEve A E k B) (few : A.queries ≤ T) :
    B.queries ≤ 2 ^ 33 * T ^ 6 * k ^ 3 * E ^ 6 :=
  calc B.queries = 2 ^ 33 * A.queries ^ 6 * k ^ 3 * E ^ 6 := by rw [eve.queries, inverseThreshold]; ring
    _ ≤ _ := by gcongr

end QuantumOracleQueries
