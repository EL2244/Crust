import KRW.Definitions
import Shared.Complexity.Definitions.CircuitClasses
import Shared.ProofSystems.Communication

/-!
# What is proved

Throughout, `M` is either the depth or the logarithm of the size. `∃ᶠ m in atTop` reads "for infinitely many `m`", and
`∀ᶠ m in atTop` reads "for all large `m`".
-/

namespace KRW

open Complexity Communication Filter

/-! ## The tight forms -/

/-- **Theorem 1.1.** For infinitely many `m` there is a non-constant `g` on `2ᵐ` bits on top of which every `f` on `m` bits is
almost free. -/
def EveryOuterFunctionIsAlmostFree : Prop :=
  ∀ (M : Measure), ∀ ε > (0 : ℝ), ∃ᶠ m : ℕ in atTop, ∃ g : BoolFn (Fin (2 ^ m)), g.NonConstant ∧
    ∀ f : BoolFn (Fin m), M.of (f ⋄ g) ≤ M.of g + ε * m

/-- By itself, a random function on `m` bits has measure `m ± o(m)`. -/
def RandomFunctionIsDeep : Prop :=
  ∀ (M : Measure), ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ForRandom m fun f => |M.of f - m| ≤ ε * m

/-- **Corollary 1.2.** Neither a random outer function nor a hardest one adds a fixed fraction of its measure. -/
def RandomOuterFunctionFallsShort : Prop :=
  ∀ (M : Measure) (α c c' : ℝ), 0 ≤ c → c < α → ∃ᶠ m : ℕ in atTop, ∃ g : BoolFn (Fin (2 ^ m)), g.NonConstant ∧
    let fallsShort (f : BoolFn (Fin m)) := M.of (f ⋄ g) < α * M.of f + M.of g - c * lg (2 ^ m) - c' * lg m
    ForRandom m fallsShort ∧ ∀ f, (∀ f' : BoolFn (Fin m), M.of f' ≤ M.of f) → fallsShort f

/-- **The tight forms of the conjecture are false**: a loss of `c log(mn) + O(1)` with `c < 1` is not enough. -/
def TightFormsAreFalse : Prop := ∀ (M : Measure) (c C : ℝ), c < 1 → ¬ Conjecture M (fun mn => c * lg mn + C) .total

/-! ## Any logarithmic loss -/

/-- The reading `H` is false if the inner function may be partial. For total functions it implies `coNP ⊆ NP/poly`, and so the
collapse of the polynomial hierarchy. -/
def FalseUnlessCollapse (H : Version → Prop) : Prop :=
  ¬ H .mayBePartial ∧ (H .total → coNP ⊆ withAdvice NP ∧ PH = SigmaP 3)

/-- **Theorem 1.3**, on a loss of `c log(mn)` for any constant `c`. -/
def AnyLogarithmicLoss : Prop := ∀ (M : Measure) (c : ℝ), FalseUnlessCollapse (Conjecture M fun mn => c * lg mn)

/-- **Theorem 11.3**, on a function composed with itself. -/
def ComposedWithItself : Prop := ∀ M : Measure, FalseUnlessCollapse (SelfComposition M)

/-- **Theorems 11.1 and 11.2, and the other middle rows of Table 1**, on much weaker hypotheses. -/
def WeakerHypotheses : Prop :=
  ∀ M : Measure, FalseUnlessCollapse (Minimum M) ∧ FalseUnlessCollapse (EveryInner M) ∧
    FalseUnlessCollapse (Fractions M) ∧ FalseUnlessCollapse (RandomOuter M)

/-- **Proposition 14.2.** A loss of `c logᵃ(mn)` with `a < 2` is not enough for partial functions. For total functions, it
would give `coNP` nondeterministic circuits of size `2^O(logᵃ N)`. -/
def LargerLosses : Prop :=
  ∀ (M : Measure) (a c : ℝ), 1 ≤ a → a < 2 →
    ¬ Conjecture M (fun mn => c * lg mn ^ a) .mayBePartial ∧
    (Conjecture M (fun mn => c * lg mn ^ a) .total → ∀ A ∈ coNP, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ∃ (w s : ℕ) (V : BoolFn (Fin N ⊕ Fin w)), InSize .binary V s ∧ lg s ≤ C * lg N ^ a ∧
        ∀ x, List.ofFn x ∈ A ↔ ∃ y, V (Sum.elim x y))

/-! ## What is left of the conjecture -/

/-- **Proposition 10.9.** Under the weak conjecture, the `g` of Theorem 1.1 is an explicit chain, for every large `m`. -/
def ExplicitUnderWeakConjecture : Prop :=
  WeakConjecture → ∀ (M : Measure), ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    let l := 2 ^ ⌈(m : ℝ) ^ (3 / 4 : ℝ)⌉₊
    let t := m * l
    let N := 2 ^ m / (3 * t ^ 2)
    Fintype.card (ChainBit N l t) ≤ 2 ^ m ∧ (chain N l t).NonConstant ∧
      ∀ f : BoolFn (Fin m), M.of (f ⋄ chain N l t) ≤ M.of (chain N l t) + ε * m

/-- **Section 6.** The weak conjecture implies `P ⊄ NC¹`, and so does the conjecture with any polylogarithmic loss. -/
def OpenFormsSeparate : Prop :=
  (WeakConjecture → ¬ P ⊆ NC 1) ∧
    ∀ (M : Measure) (a : ℕ) (c : ℝ), Conjecture M (fun mn => c * lg mn ^ a) .total → ¬ P ⊆ NC 1

/-- **Section 6, with Lemma 11.5.** Each of the weaker hypotheses would imply `P ⊄ NC¹` as well. -/
def WeakerHypothesesSeparate : Prop :=
  ∀ (M : Measure), ∀ H ∈ [SelfComposition, Minimum, EveryInner, Fractions, RandomOuter], H M .total → ¬ P ⊆ NC 1

/-! ## The example without cryptography -/

/-- **Theorem B.1 and Remark B.7.** A monotone `g` needs `Ω(n² / log n)` leaves even with XOR gates, and so depth at least
about `2 log n`. But `g ⋄ g` has a monotone formula of depth `3 log n + O(1)`, and as many bits of communication solve the
strong composition. -/
def ElementaryExample : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ g : BoolFn (Fin n), Monotone g ∧
    (∀ F : BinaryFormula (Fin n), F.eval = g → c * n ^ 2 / lg n ≤ F.size) ∧
    (∃ F : DeMorganFormula (Fin n × Fin n), F.IsMonotone ∧ F.eval = g ⋄ g ∧ F.depth ≤ 3 * lg n + C) ∧
    ∃ π : Protocol _ _ _, π.Solves (StrongComposition g g) ∧ π.cost ≤ 3 * lg n + C

/-- **Proposition B.8.** A family `G` that is computable in polynomial time needs `Ω(k³ / log k)` leaves, but `G ⋄ G` has depth
`5 log k + O(1)`. -/
def ExplicitExample : Prop :=
  ∃ G : ∀ k, BoolFn (Fin (3 * k ^ 2)), (PolyTime fun x : Σ k, Fin (3 * k ^ 2) → Bool => G x.1 x.2) ∧
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, c * k ^ 3 / lg k ≤ L (G k) ∧ D (G k ⋄ G k) ≤ 5 * lg k + C

end KRW
