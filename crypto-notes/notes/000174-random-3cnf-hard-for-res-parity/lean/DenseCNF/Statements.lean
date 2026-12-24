import DenseCNF.Definitions
import Shared.ProofSystems.Expansion
import Shared.ProofSystems.Algebraic
import Shared.Complexity.Definitions.Classes
/-!
# The results of the paper

All are proved without assumptions; `DenseCNF.Main` lists the proofs.
-/
noncomputable section
namespace DenseCNF
open ProofSystems Complexity Filter Asymptotics

/-! ## The setting

These known facts show that the lower bounds are about refutations that exist, in a system that can do what it
should. -/

/-- Res(⊕) is sound and contains resolution, which refutes every unsatisfiable CNF in size `2 ^ (n + 1)`. -/
def SoundAndComplete : Prop :=
  ∀ (n : ℕ) (Φ : CNF (Fin n)),
    (∀ S, HasRefutation Φ.toLinear S → ¬Φ.Satisfiable) ∧
    (∀ S, HasResolutionRefutation Φ S → HasRefutation Φ.toLinear S) ∧
    (¬Φ.Satisfiable → HasResolutionRefutation Φ (2 ^ (n + 1)))

/-- Res(⊕) simulates Gaussian elimination: it refutes `m` contradictory linear equations in `2 m + 1` lines. -/
def GaussianElimination : Prop :=
  ∀ (V : Type) (system : List (LinearEquation V)), (¬∃ x, ∀ e ∈ system, parity x e.1 = e.2) →
    HasRefutation (system.map fun e => [e]) (2 * system.length + 1)

/-- A random 3-CNF with at least `5.2 n` clauses is unsatisfiable. -/
def Unsatisfiable : Prop :=
  ∀ m : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, (5.2 : ℝ) * n ≤ m n) → AlmostAll 3 m fun _ Φ => ¬Φ.Satisfiable

/-! ## Random formulas -/

/-- **Theorem 1.1 (random formulas).** With `o(n ^ (k - 1))` clauses, every refutation of a random `k`-CNF, in Res(⊕) or
in resolution, has size `S` with `log S ≥ c (t / log³ n) ^ (1/10)`. -/
def RandomFormulas : Prop :=
  ∀ k ≥ 3, ∃ c > (0 : ℝ), ∀ m : ℕ → ℕ,
    (∀ᶠ n in atTop, n ≤ m n) → (fun n => (m n : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ (k - 1)) →
    AlmostAll k m fun n Φ =>
      let S : ℝ := 2 ^ (c * (sparsity k n (m n) / Real.logb 2 n ^ 3) ^ (1 / 10 : ℝ))
      NeedsSize Φ.toLinear S ∧ NeedsResolutionSize Φ S

/-- **The case in the title.** A random 3-CNF with `n ^ (2 - ε)` clauses is unsatisfiable, and needs size
`2 ^ n ^ (ε/10 - o(1))`. -/
def NearlyQuadratic : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ →
    AlmostAll 3 (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) fun n Φ =>
      ¬Φ.Satisfiable ∧ NeedsSize Φ.toLinear (2 ^ (n : ℝ) ^ (ε / 10 - δ))

/-- **Theorem 6.1 (constant density).** With `O(n)` clauses, a random 3-CNF needs size `2 ^ Ω(n)`. -/
def ConstantDensity : Prop :=
  ∀ Δ > (0 : ℝ), ∃ c > (0 : ℝ), AlmostAll 3 (fun n => ⌊Δ * n⌋₊) fun n Φ => NeedsSize Φ.toLinear (2 ^ (c * n))

/-- **The upper bound** of Fu and of Beame, Karp, Pitassi and Saks, which Section 1 quotes: size `2 ^ O(t)` times a
polynomial is enough, even in tree-like resolution. Here the polynomial is linear. -/
def UpperBound : Prop :=
  ∀ k ≥ 3, ∃ C : ℝ, ∀ m : ℕ → ℕ, (∀ᶠ n in atTop, 2 ^ k * n ≤ m n) →
    AlmostAll k m fun n Φ => HasTreeLikeRefutation Φ (2 ^ (C * (sparsity k n (m n) + 1)) * n)

/-- **Theorem 1.1 allows nearly as many clauses as possible:** with `n ^ (k - 1)` of them the size is linear. -/
def EasyAtThreshold : Prop :=
  ∀ k ≥ 3, ∃ C : ℝ, AlmostAll k (fun n => n ^ (k - 1)) fun n Φ => HasTreeLikeRefutation Φ (C * n)

/-! ## Expanding formulas -/

/-- **Theorem 9.1 (expanding formulas).** If any `j ≤ θ` clauses contain at least `(1 + γ) j` variables, then the size
is `2 ^ Ω((θ γ³) ^ (1/10))`, whatever the width of the clauses and the number of variables. -/
def ExpandingFormulas : Prop :=
  ∃ c > (0 : ℝ), ∀ (n : ℕ) (Φ : CNF (Fin n)) (θ γ : ℝ), 2 ≤ θ → 0 < γ → γ ≤ 1 → Φ.Expands θ (1 + γ) →
    let S : ℝ := 2 ^ (c * (θ * γ ^ 3) ^ (1 / 10 : ℝ))
    NeedsSize Φ.toLinear S ∧ NeedsResolutionSize Φ S

/-- **Theorem 9.4.** The same holds for linear clauses, with rank in place of the number of variables. -/
def ExpandingRank : Prop :=
  ∃ c > (0 : ℝ), ∀ (n : ℕ) (Φ : List (LinearClause (Fin n))) (θ γ : ℝ), 2 ≤ θ → 0 < γ → γ ≤ 1 →
    (∀ R : List (LinearClause (Fin n)), R.Sublist Φ → R.length ≤ θ → (1 + γ) * R.length ≤ rank R) →
    NeedsSize Φ (2 ^ (c * (θ * γ ^ 3) ^ (1 / 10 : ℝ)))

/-- **Theorem 12.3.** If any `j ≤ α n` clauses of a 3-CNF contain at least `7 j / 4` variables, then the size is
`2 ^ Ω(n)`. -/
def ExpandingOnLinearSets : Prop :=
  ∀ α > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ Φ : CNF (Fin n),
    Φ.WidthAtMost 3 → Φ.Expands (α * n) (7 / 4) → NeedsSize Φ.toLinear (2 ^ (c * n))

/-! ## Lifting and its consequences -/

/-- **Theorem 5.1 (lifting).** If `F` has no resolution refutation of width at most `L`, then `F ∘ Maj₅` needs size
`2 ^ Ω(L ^ (1/10))`. -/
def Lifting : Prop :=
  ∃ c > (0 : ℝ), ∀ (n L : ℕ) (F : CNF (Fin n)) (Φ : CNF (Fin n × Fin 5)), IsLift F Φ →
    (¬∃ lines, Resolution.Refutation F lines ∧ lines.WidthAtMost L) →
    NeedsSize Φ.toLinear (2 ^ (c * (L : ℝ) ^ (1 / 10 : ℝ)))

/-- Every CNF has a lift, and for bounded width it is larger by only a constant factor. -/
def SmallLifts : Prop :=
  ∀ (n k : ℕ) (F : CNF (Fin n)), F.WidthAtMost k →
    ∃ Φ, IsLift F Φ ∧ Φ.WidthAtMost (5 * k) ∧ Φ.length ≤ 16 ^ k * F.length

/-- **Theorem 11.2 (pigeonhole principle).** With `n = 2 ^ ℓ` holes and any larger number of pigeons, the size is
`2 ^ Ω((n / log² n) ^ (1/10))`. -/
def Pigeonhole : Prop :=
  ∃ c > (0 : ℝ), ∀ m ℓ : ℕ, 1 ≤ ℓ → 2 ^ ℓ < m → ¬(binaryPigeonhole m ℓ).Satisfiable ∧
    NeedsSize (binaryPigeonhole m ℓ).toLinear (2 ^ (c * (2 ^ ℓ / ℓ ^ 2 : ℝ) ^ (1 / 10 : ℝ)))

/-- **Corollary 11.6.** Some CNFs with `O(n)` clauses of constant width have Nullstellensatz refutations of constant
degree modulo 2, and need size `2 ^ Ω(n ^ (1/10))`. -/
def NullstellensatzSeparation : Prop :=
  ∃ C : ℕ, ∃ c > (0 : ℝ), ∀ n ≥ 1, ∃ (V : Type) (_ : DecidableEq V) (Φ : CNF V),
    Φ.length ≤ C * n ∧ Φ.WidthAtMost C ∧ Nullstellensatz.RefutableInDegree (Φ.equations (ZMod 2)) C ∧
    NeedsSize Φ.toLinear (2 ^ (c * (n : ℝ) ^ (1 / 10 : ℝ)))

/-! ## Proof search

On the tape of a Turing machine, the variables of a formula are numbered in unary. -/

/-- **Theorem 11.7 (hardness of proof search).** A polynomial-time map turns each 3-CNF `F` into an unsatisfiable CNF of
length `N`, with a resolution refutation of size `O(N)` if `F` is satisfiable, and with no Res(⊕) refutation smaller
than `2 ^ N ^ (1/100)` if it is not. The length `N` is at least that of `F`, so a constant map will not do. -/
def ProofSearch : Prop :=
  ∃ (reduce : CNF ℕ → CNF ℕ) (C : ℝ), PolyTime reduce ∧ ∀ F : CNF ℕ, F.WidthAtMost 3 →
    let Φ := reduce F
    let N : ℝ := Φ.size
    F.size ≤ N ∧ ¬Φ.Satisfiable ∧
      (F.Satisfiable → HasResolutionRefutation Φ (C * N)) ∧
      (¬F.Satisfiable → NeedsSize Φ.toLinear (2 ^ N ^ (1 / 100 : ℝ)))

/-- **The least size of a Res(⊕) refutation is NP-hard to approximate** within a factor `2 ^ N ^ c`: each language in NP
reduces to telling whether an unsatisfiable CNF has a refutation of size `s`, or needs that many times more. -/
def HardToApproximate : Prop :=
  ∃ c > (0 : ℝ), ∀ L ∈ NP, ∃ reduce : List Bool → CNF ℕ × ℕ, PolyTime reduce ∧ ∀ x,
    let (Φ, s) := reduce x
    ¬Φ.Satisfiable ∧
      (x ∈ L → ∃ lines, ParityResolution.Refutation Φ.toLinear lines ∧ lines.length ≤ s) ∧
      (x ∉ L → ∀ lines, ParityResolution.Refutation Φ.toLinear lines → s * (2 : ℝ) ^ (Φ.size : ℝ) ^ c < lines.length)

/-- Some Turing machine finds a Res(⊕) refutation of every unsatisfiable CNF, in time polynomial in the lengths of the
formula and of its shortest refutation. Lengths are in bits, which allows more time than a count of lines would. -/
def Automatable : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), ∀ (Φ : CNF ℕ) lines, ParityResolution.Refutation Φ.toLinear lines →
    ∃ found, ParityResolution.Refutation Φ.toLinear found ∧
      M.Outputs (encode Φ) (encode found) (poly c (codeLength Φ + codeLength lines))

/-- **Res(⊕) is not automatable unless P = NP.** -/
def NotAutomatable : Prop := Automatable → P = NP

/-- The converse is not in the paper. It shows that `Automatable` does not fail for some trivial reason. -/
def AutomatableOtherwise : Prop := P = NP → Automatable

end DenseCNF
