import GroupDiameter.Definitions
import Shared.Probability.Entropy.Definitions

/-!
# What is proved

These are the claims of the paper's introduction, in its order, and the closing remark of its front page. `Main.lean`
proves every one, with nothing assumed. (The open problem `LogarithmicThreshold` is not a claim, and occurs only as the
hypothesis of that last remark.) The words "for large `n`" are written `∀ᶠ n in atTop`.
-/

open Equiv Filter MulAction Real

namespace GroupDiameter

/-! ## The diameter -/

/-- **Theorem 1.1.** For any generating set of the symmetric or alternating group on `n` points, every element of the
group is a product of at most `exp(C log³ n / log log n)` generators. -/
def DiameterBound : Prop :=
  ∃ C : ℝ, ∀ n ≥ 3, ∀ G : Subgroup (Perm (Fin n)), G = ⊤ ∨ G = alternatingGroup (Fin n) →
    ∀ S : Set (Perm (Fin n)), Subgroup.closure S = G →
      ∀ g ∈ G, IsProductOfAtMost (exp (C * log n ^ 3 / log (log n))) S g

/-- **The title.** Every connected Cayley graph of either group has diameter `exp(O(log³ n / log log n))`. -/
def CayleyDiameterBound : Prop :=
  ∃ C : ℝ, ∀ n ≥ 3,
    (∀ S : Set (Perm (Fin n)), Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).ediam ≤ ⌊exp (C * log n ^ 3 / log (log n))⌋₊) ∧
    (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).ediam ≤ ⌊exp (C * log n ^ 3 / log (log n))⌋₊)

/-! ## Mixing a few points -/

/-- The least possible value of `a_t(μ)` is 1, and it is taken exactly when `g • x` is uniform for every `x`. The excess
over 1 is the χ²-divergence of `g • x` from uniform, averaged over `x`. (There are tuples if and only if `t ≤ n`.) -/
def CollisionsMeasureUniformity : Prop :=
  ∀ (n t : ℕ) [Nonempty (Tuple n t)] (μ : Law (Perm (Fin n))),
    1 ≤ collisions t μ ∧
    (collisions t μ = 1 ↔ ∀ x : Tuple n t, μ.map (· • x) = unif (Tuple n t)) ∧
    collisions t μ - 1 = (unif (Tuple n t)).ex fun x => chiSq (μ.map (· • x)) (unif (Tuple n t))

/-- For the uniform measure on a subgroup, `a_t` is the number of its orbits on tuples. -/
def CollisionsCountOrbits : Prop :=
  ∀ (n t : ℕ) (G : Subgroup (Perm (Fin n))),
    collisions t (unifSubgroup G) = Nat.card (orbitRel.Quotient G (Tuple n t))

/-- **Lemma 8.1.** If `S` contains the identity and generates a `t`-transitive group, then the walk with uniform steps
in `S` mixes `t` points after `|S|² n^(4t)` steps. -/
def FewPointsMix : Prop :=
  ∀ (n t : ℕ) (S : Finset (Perm (Fin n))) (one_mem : 1 ∈ S), t ≤ n →
    IsMultiplyPretransitive (Subgroup.closure (S : Set (Perm (Fin n)))) (Fin n) t →
      Mixes (unifOn S ⟨1, one_mem⟩ ^ (S.card ^ 2 * n ^ (4 * t))) t

/-- However many generators of a `t`-transitive group we are given, some walk that at each step rests or multiplies by
one of them mixes `t` points in `n^O(t)` steps. -/
def SomeWalkMixesFewPoints : Prop :=
  ∀ (n t : ℕ) (S : Set (Perm (Fin n))), 1 ≤ t → t ≤ n → IsMultiplyPretransitive (Subgroup.closure S) (Fin n) t →
    ∃ μ : Law (Perm (Fin n)), ↑μ.support ⊆ insert 1 S ∧ Mixes (μ ^ n ^ (4 * t + 4)) t

/-! ## Doubling -/

/-- For large `n`, the threshold lies between `log² n / log log n` and a million times that. -/
def ThresholdOrder : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ t ≤ n,
    (PastThreshold n t → log n ^ 2 / log (log n) ≤ t) ∧ (10 ^ 6 * (log n ^ 2 / log (log n)) ≤ t → PastThreshold n t)

/-- **Theorem 1.3 (the doubling theorem).** If two measures mix `t` points, where `t` lies between the threshold and
`n / 3`, then their convolution has `a_t' ≤ 1 + 3 / t`, for `t' = ⌊t + t log t / (40 log n)⌋`. -/
def DoublingTheorem : Prop :=
  ∀ (n t : ℕ) (μ₁ μ₂ : Law (Perm (Fin n))), PastThreshold n t → 3 * t ≤ n → Mixes μ₁ t → Mixes μ₂ t →
    collisions (afterDoubling n t) (μ₁ * μ₂) ≤ 1 + 3 / t

/-- In particular the convolution mixes `t'` points, which is `Ω(t log t / log n)` more than before. -/
def DoublingMixesMore : Prop :=
  ∀ (n t : ℕ) (μ₁ μ₂ : Law (Perm (Fin n))), PastThreshold n t → 3 * t ≤ n → Mixes μ₁ t → Mixes μ₂ t →
    Mixes (μ₁ * μ₂) (afterDoubling n t) ∧ t + t * log t / (41 * log n) ≤ afterDoubling n t

/-- **Lemma 7.1.** Past the threshold, a convolution of `(log n / log t)^(30 log n)` measures, each of which mixes `t`
points, mixes `⌊n / 3⌋` points. That many factors come from `O(log n log log n)` doublings. -/
def ThirdOfThePoints : Prop :=
  ∀ (n t : ℕ) (μs : List (Law (Perm (Fin n)))), PastThreshold n t → (∀ μ ∈ μs, Mixes μ t) →
    (log n / log t) ^ (30 * log n) ≤ μs.length → Mixes μs.prod (n / 3)

/-- A convolution of at least `r` measures, each of which mixes a third of the points, is close to uniform on the whole
group, except for a possible bias in its sign. The number `r` does not depend on `n`. -/
def ThirdToWholeGroup : Prop :=
  ∃ r ≥ 1, ∃ C : ℝ, ∀ n ≥ 1, ∀ μs : List (Law (Perm (Fin n))),
    (∀ μ ∈ μs, Mixes μ (n / 3)) → r ≤ μs.length → UniformUpToSign (C / n) μs.prod

/-- **Theorem 1.4.** A convolution of `C (log n / log t)^(30 log n)` measures, each of which mixes a number `t` of
points that is past the threshold, is uniform up to sign, with relative error `C / n`. -/
def WholeGroup : Prop :=
  ∃ C : ℝ, ∀ (n t : ℕ) (μs : List (Law (Perm (Fin n)))), PastThreshold n t → (∀ μ ∈ μs, Mixes μ t) →
    C * (log n / log t) ^ (30 * log n) ≤ μs.length → UniformUpToSign (C / n) μs.prod

/-- All the points after the threshold together cost only a factor `n^O(log log n)`: if a walk that rests or steps by an
element of `S` passes the threshold in `m` steps, then words of length `n^(C log log n) m` reach all that
`S` generates. -/
def DiameterFromMixing : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (S : Set (Perm (Fin n))) (μ : Law (Perm (Fin n))) (t m : ℕ),
    ↑μ.support ⊆ insert 1 S → PastThreshold n t → 1 ≤ m → Mixes (μ ^ m) t →
      ∀ g ∈ Subgroup.closure S, IsProductOfAtMost ((n : ℝ) ^ (C * log (log n)) * m) S g

/-! ## The case of a subgroup -/

/-- **The bound of Bochert and Jordan.** A `t`-transitive group of large degree, with `t` past the threshold, contains
the alternating group. -/
def JordanBound : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (t : ℕ) (G : Subgroup (Perm (Fin n))),
    PastThreshold n t → IsMultiplyPretransitive G (Fin n) t → alternatingGroup (Fin n) ≤ G

/-- **Example 1.5.** The uniform measure on the affine group mixes four points, and no power of it mixes five. -/
def AffineExample : Prop :=
  ∀ d ≥ 4, ∀ e : Fin (2 ^ d) ≃ (Fin d → ZMod 2),
    let μ := unifSubgroup (affineGroup e)
    collisions 3 μ = 1 ∧ collisions 4 μ = 2 ∧ ∀ r ≥ 1, collisions 5 (μ ^ r) = 6

/-- Hence some threshold is needed. For `t ≤ 4`, the conclusion of Theorem 1.4 fails for this measure with any number of
factors, for arbitrarily large `n`, and even with any error below 1 in place of `C / n`. -/
def ThresholdIsNeeded : Prop :=
  ∀ d ≥ 4, ∀ e : Fin (2 ^ d) ≃ (Fin d → ZMod 2),
    let μ := unifSubgroup (affineGroup e)
    (∀ t ≤ 4, Mixes μ t) ∧ ∀ (r : ℕ), ∀ ε < 1, ¬UniformUpToSign ε (μ ^ r)

/-! ## If the threshold could be lowered -/

/-- A positive answer to **Problem 3.1**: Theorem 1.4 with a threshold of order `log n`. This is open, and is not
claimed. -/
def LogarithmicThreshold : Prop :=
  ∃ C' C : ℝ, ∀ (n t : ℕ) (μs : List (Law (Perm (Fin n)))), 2 ≤ t ∧ C' * log n ≤ t → (∀ μ ∈ μs, Mixes μ t) →
    C * (log n / log t) ^ (30 * log n) ≤ μs.length → UniformUpToSign (C / n) μs.prod

/-- A positive answer would tighten the bound in Theorem 1.1 to `exp(O(log² n))`. -/
def DiameterIfLogarithmicThreshold : Prop :=
  LogarithmicThreshold → ∃ C : ℝ, ∀ n ≥ 3, ∀ G : Subgroup (Perm (Fin n)), G = ⊤ ∨ G = alternatingGroup (Fin n) →
    ∀ S : Set (Perm (Fin n)), Subgroup.closure S = G → ∀ g ∈ G, IsProductOfAtMost (exp (C * log n ^ 2)) S g

end GroupDiameter
