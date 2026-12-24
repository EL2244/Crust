import QuantumEvenMansour.Basic.Points

/-! # Long chains

An *interval* is a sequence of `w` consecutive rounds, numbered from 0. Its tables are `I 0, …, I (w - 1)`, and the key
`k i` links round `i - 1` to round `i`. The three theorems on dependent round keys take `w` = 3, 4 and 6. -/

noncomputable section
namespace QuantumEvenMansour
variable {X Key : Type} [AddCommGroup X]

/-- The point `x` belongs to a chain that covers the interval, or is an endpoint of one that covers all its other rounds. -/
def Long (w : ℕ) (I : ℕ → Table X) (k : ℕ → X) (x : Point ℕ X) : Prop :=
  x.1 < w ∧ ∃ z : ℕ → X, side x.2.1 (z x.1 + k x.1, z (x.1 + 1)) = x.2.2 ∧
    ∀ i < w, (z i + k i, z (i + 1)) ∈ I i ∨ (i = x.1 ∧ if x.2.1 then i = 0 else i + 1 = w)

/-- The hypothesis on the round keys inside an interval. -/
def Suitable [Fintype X] [Fintype Key] [Nonempty Key] (w : ℕ) (k : Key → ℕ → X) : Prop :=
  (w = 3 ∧ (law fun K => (k K 1, k K 2)) = unif (X × X)) ∨
    ((w = 4 ∨ w = 6) ∧ ∀ i, 0 < i → i < w → Function.Injective (k · i))

/-- The paper's η, for `M` keys and databases of size `t`. It bounds the squared error of a query up to a constant. -/
def eta (w n M t : ℕ) : ℝ :=
  if w = 3 then 1 / 2 ^ n else if w = 4 then n ^ 3 / M else (1 + n ^ 3 * t ^ 2 / 2 ^ n) / M

end QuantumEvenMansour
