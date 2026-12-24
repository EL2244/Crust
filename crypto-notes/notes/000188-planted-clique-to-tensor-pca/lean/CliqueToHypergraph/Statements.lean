import CliqueToHypergraph.Definitions

/-!
# What is proved

The two theorems of the introduction, the quantitative form of the first, the extension of the second, and what remains
of both if only cliques of the one size `√(N / lg N)` are supposed to be hard.
-/

namespace CliqueToHypergraph

open Filter Topology

/-- The logarithm to base two. -/
scoped notation "lg" => Real.logb 2

/-- For all large `n`, no circuit of polynomial size solves tensor PCA of order `P` with probability 0.95. -/
def PcaIsHard (P : ℕ) (strength : ℕ → ℝ) : Prop :=
  ∀ C : ℕ, ∀ᶠ n in atTop, ¬ PcaSolvable P n (strength n) (n ^ C) 0.95

/-- In hypergraphs of every order, a set of between `n ^ (1/3)` and `√n / ln n` vertices that is planted with
polynomially small bias is hard to find. -/
def FaintSetsAreHard : Prop :=
  ∀ P ≥ 2, ∀ δ : ℝ, 0 < δ → ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ θ : ℝ, |θ| ≤ (n : ℝ) ^ (-δ) → ∀ s : ℕ, (n : ℝ) ^ (1 / 3 : ℝ) ≤ s → s ≤ √n / Real.log n →
      ¬ Findable n s (withDenseSubhypergraph P θ) (n ^ C) 0.95

/-- **Theorem 1.3.** If planted cliques of every size `o(√N)` are hard to find, then tensor PCA of order `P` is hard at
every strength `o(n ^ (P / 4))`. -/
def CliqueToTensorPca : Prop :=
  PlantedCliqueAssumption → ∀ P ≥ 3, ∀ strength : ℕ → ℝ, (∀ n, 0 ≤ strength n) →
    (strength =o[atTop] fun n => (n : ℝ) ^ ((P : ℕ) / 4 : ℝ)) → PcaIsHard P strength

/-- **Theorem 1.5.** Under the same assumption, faint sets in hypergraphs are hard to find. -/
def CliqueToSubhypergraph : Prop := PlantedCliqueAssumption → FaintSetsAreHard

/-- **Theorem 5.1.** A solver for tensor PCA at a strength that is below `n ^ (P / 4)` by the factor `2 ^ (K lg² (1/α))`
gives a circuit, only polynomially larger, that finds cliques of size about `√(α N)`. -/
def Tradeoff : Prop :=
  ∀ P ≥ 3, ∃ K : ℕ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ α strength : ℝ,
    (2 : ℝ) ^ (-√(lg n) / K) ≤ α → α ≤ 1 / K →
    0 ≤ strength → strength ≤ (2 : ℝ) ^ (-(K * lg (1 / α) ^ 2)) * (n : ℝ) ^ ((P : ℕ) / 4 : ℝ) →
      ∀ W p, PcaSolvable P n strength W p → Findable ⌈n / α⌉₊ ⌈√n⌉₊ withClique ((W * n) ^ K) (p - 0.05)

/-- **After Theorem 5.1.** Under the same assumption, Theorem 1.5 extends to every bias `o(1)` and to every size
between `n ^ (1/3)` and `o(√n)`. -/
def CliqueToVanishingBias : Prop :=
  PlantedCliqueAssumption → ∀ P ≥ 2, ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) → ∀ s : ℕ → ℕ,
    (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 3 : ℝ) ≤ s n) → ((fun n => (s n : ℝ)) =o[atTop] fun n => √n) →
      ∀ C : ℕ, ∀ᶠ n in atTop, ¬ Findable n (s n) (withDenseSubhypergraph P (θ n)) (n ^ C) 0.95

/-- **Section 4.** Suppose only that cliques of some one size `(1 + o(1)) √(N / lg N)` are hard to find. Then tensor PCA
is still hard at the strength `n ^ (P / 4) / 2 ^ O((lg lg n)²)` and below, and Theorem 1.5 still holds. -/
def OneSizeSuffices : Prop :=
  ∀ κ : ℕ → ℕ, Tendsto (fun N => κ N / √(N / lg N)) atTop (𝓝 1) → CliquesAreHard κ →
    FaintSetsAreHard ∧ ∀ P ≥ 3, ∃ K : ℕ, ∀ strength : ℕ → ℝ, (∀ n, 0 ≤ strength n) →
      (∀ᶠ n : ℕ in atTop, strength n ≤ (2 : ℝ) ^ (-(K * lg (lg n) ^ 2)) * (n : ℝ) ^ ((P : ℕ) / 4 : ℝ)) →
        PcaIsHard P strength

end CliqueToHypergraph
