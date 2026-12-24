import ParityThreshold.Definitions

/-!
# How many threshold gates parity needs: what is proved

The results of the abstract and the introduction, with the paper's constants. Nothing is assumed.
-/

namespace ParityThreshold

open Complexity Real

/-- **The counting circuit.** If the count of ones has `d - 1` digits in an even base `q`, then parity has a threshold
circuit with at most `(d - 1) (q - 1) + 1` gates and depth at most `d`. The weights of each gate total at most
`n + q ^ (d - 1)`. -/
def CountingCircuit : Prop :=
  ∀ n d q : ℕ, 2 ≤ d → Even q → n < q ^ (d - 1) →
    InSizeDepth (smallWeights (n + q ^ (d - 1))) (parity n) ((d - 1) * (q - 1) + 1) d

/-- **Theorem 1.1.** A threshold circuit of depth exactly `d` that computes the parity of `n` bits has more than
`(d - 1) / 10⁵ · (n / ⌈log n⌉²) ^ (1 / (d - 1))` gates. -/
def ParityLowerBound : Prop :=
  ∀ n d : ℕ, 3 ≤ n → 2 ≤ d →
    ∀ C : Circuit (Fin n) Unit, C.Over .threshold → HasDepth C d → (∀ x, C.eval x () = parity n x) →
      (d - 1 : ℝ) / 10 ^ 5 * (n / ⌈logb 2 n⌉₊ ^ 2 : ℝ) ^ (1 / (d - 1) : ℝ) < C.size

/-- **Counting is optimal up to a factor `O((log n) ^ (2 / (d - 1)))`.** For fixed `d`, parity has threshold circuits of
depth at most `d` with `O(n ^ (1 / (d - 1)))` gates, each with weights that total `O(n)`. No circuit of depth at most `d` is
smaller by more than that factor, whatever its weights. -/
def CountingIsOptimal : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n →
    (∃ s W : ℕ, InSizeDepth (smallWeights W) (parity n) s d ∧ s ≤ C * (n : ℝ) ^ (1 / (d - 1) : ℝ) ∧ W ≤ C * (n : ℝ)) ∧
    (∀ s, InSizeDepth .threshold (parity n) s d →
      c * (n : ℝ) ^ (1 / (d - 1) : ℝ) / logb 2 n ^ (2 / (d - 1) : ℝ) ≤ s)

/-- **The circuit must be right on every input.** To be right on 99% of them, `O(n ^ (1 / (2 (d - 1))))` gates suffice. -/
def MostInputsNeedFewerGates : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ (f : (Fin n → Bool) → Bool) (s : ℕ),
    InSizeDepth .threshold f s d ∧ s ≤ C * (n : ℝ) ^ (1 / (2 * (d - 1)) : ℝ) ∧
      99 / 100 ≤ (unif (Fin n → Bool)).pr fun x => f x = parity n x

/-- **Theorem 1.2.** If `k ≥ log² (32 m)` and `n ≥ 10⁵ m k`, then any `m` threshold functions of `n` bits are constant on a
common subcube of dimension `k`. -/
def CommonSubcube : Prop :=
  ∀ n m k : ℕ, 0 < m → logb 2 (32 * m) ^ 2 ≤ k → 10 ^ 5 * m * k ≤ n →
    ∀ f : Fin m → (Fin n → Bool) → Bool, (∀ g, IsThreshold (f g)) →
      ∃ (a : Fin n → Bool) (S : Finset (Fin n)), S.card = k ∧ ∀ g, ∀ x ∈ subcube a S, f g x = f g a

/-- **Theorem 1.2 in the words of the abstract.** Any `m` threshold functions are constant on a common subcube of dimension
`Ω(n / m)`, whenever `n / m` is a large enough multiple of `log² (2 m)`. -/
def LargeCommonSubcube : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ n m : ℕ, 0 < m → C * logb 2 (2 * m) ^ 2 ≤ (n / m : ℝ) →
    ∀ f : Fin m → (Fin n → Bool) → Bool, (∀ g, IsThreshold (f g)) →
      ∃ (a : Fin n → Bool) (S : Finset (Fin n)), c * (n / m : ℝ) ≤ S.card ∧ ∀ g, ∀ x ∈ subcube a S, f g x = f g a

/-- **Every exponent `r > 1` will do.** Making `m` threshold functions constant divides the dimension by `O(m ^ r)`, with no
condition on `k`. -/
def EveryExponentAboveOne : Prop :=
  ∀ r : ℝ, 1 < r → ∃ C : ℝ, ∀ n m k : ℕ, 0 < m → C * (m : ℝ) ^ r * k ≤ n →
    ∀ f : Fin m → (Fin n → Bool) → Bool, (∀ g, IsThreshold (f g)) →
      ∃ (a : Fin n → Bool) (S : Finset (Fin n)), S.card = k ∧ ∀ g, ∀ x ∈ subcube a S, f g x = f g a

/-- **The dimension in Theorem 1.2 is optimal up to the constant.** Some `m` threshold functions of `n` bits are constant on
no common subcube of dimension more than `n / (m + 1)`. -/
def SubcubeIsOptimal : Prop :=
  ∀ n m : ℕ, ∃ f : Fin m → (Fin n → Bool) → Bool, (∀ g, IsThreshold (f g)) ∧
    ∀ (a : Fin n → Bool) (S : Finset (Fin n)), (∀ g, ∀ x ∈ subcube a S, f g x = f g a) → (S.card : ℝ) ≤ n / (m + 1)

/-- **The weights are arbitrary.** The library defines threshold gates by integer weights of any size. They are exactly the
gates that compute threshold functions with real weights. -/
def WeightsAreArbitrary : Prop := ∀ g : Gate, GateSet.threshold g ↔ IsThreshold g.fn

end ParityThreshold
