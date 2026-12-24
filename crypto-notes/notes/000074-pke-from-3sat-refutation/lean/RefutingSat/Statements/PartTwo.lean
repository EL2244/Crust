import RefutingSat.Statements
import RefutingSat.Definitions.PartTwo
import PlainMinRank.Definitions
import ThreeXors.Paper.General.Statements

/-!
# The more detailed theorems of Part II

They mention notions from two other papers: the obfuscators and the general construction of *Three XORs*, and the problem
and the scheme of *Encryption from plain MinRank*.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Filter
open ThreeXors.Paper (AlmostPerfectObfuscationExists Setting EncryptionWorks)

/-! ## The obfuscator -/

/-- The conclusion (Subexponential) of Section 7: an obfuscator, and encryption against chosen ciphertexts. Both run in
polynomial time and are `2 ^ t`-secure. The obfuscator is correct in a stronger sense than usual. For all but a fraction
`2 ^ -t` of its coins, it is correct on all circuits at once. -/
def SubexponentialConclusion : Prop :=
  AlmostPerfectObfuscationExists (AtSize (2 ^ ·)) ∧ CCAEncryptionExists (AtSize (2 ^ ·))

/-- **Theorem 7.2, second part.** This is the second part of Theorem 1.1, with that stronger correctness. -/
def SubexponentialFromDenseFormulas : Prop :=
  ∀ model, ∀ δ > (0 : ℝ), RefutationIsHard model 3 dense (fun n => 2 ^ n ^ δ) → SubexponentialConclusion

/-! ## The scheme of *Three XORs* -/

/-- **Section 3.** Whatever the constants of *Three XORs* are, there is a setting in which hardness of refutation gives
the hypothesis of Definition 7.6, at the levels that Theorem 7.7 asks for. -/
def HypothesisFromDenseFormulas : Prop :=
  ∀ κ > 0, ∀ c₀, ∃ s : Setting κ c₀, ∀ model,
    ((∀ c : ℕ, RefutationIsHard model 3 dense fun n => n ^ c) → ∀ q, ∀ᶠ z in atTop, s.Hypothesis z (2 ^ (q * z))) ∧
    ∀ δ > (0 : ℝ), RefutationIsHard model 3 dense (fun n => 2 ^ n ^ δ) →
      ∃ r > 0, ∀ᶠ z in atTop, s.Hypothesis z (2 ^ 2 ^ (z / r))

/-- So the schemes `E` of its security theorem, which exist by `ThreeXors.Paper.general_construction`, resist every
polynomial size in some setting. At the scale `m` they run in time `2 ^ O(m)`. -/
def SchemeFromDenseFormulas : Prop :=
  ∀ κ > 0, ∀ c₀ a₀ a E, EncryptionWorks κ c₀ a₀ a E → ∃ s, ∀ model,
    (∀ c : ℕ, RefutationIsHard model 3 dense fun n => n ^ c) →
      ∀ q, ∀ᶠ m in atTop, ∃ h, (E ⟨s, m, h⟩).scheme.CCA (2 ^ (q * m)) (1 / 2 ^ (q * m))

/-! ## The forger -/

/-- **Lemma 8.3.** If refutation is hard, then some distribution of formulas looks random although at least half
of it is satisfiable. The loss in size is polynomial. This holds for `k`-partite formulas, as printed, and for the usual
ones, as in Section 2.1, at every density, also at Feige's. -/
def ForgerExists : Prop :=
  ∃ c : ℕ, ∀ (k n m S : ℕ) [NeZero n], 0 < S →
    (PartiteHardToRefute k n m ((S + k * n * m + 2) ^ c) →
      ∃ forged : Law (Formula k n m), 1 / 2 ≤ forged.pr PartiteSatisfiable ∧ forged ≈[S, 1 / S] unif _) ∧
    ∀ model, HardToRefute model k n m ((S + k * n * m + 2) ^ c) →
      ∃ forged : Law (Formula k n m), 1 / 2 ≤ forged.pr Satisfiable ∧ forged ≈[S, 1 / S] randomFormula model k n m

/-! ## The hint problem -/

/-- **Theorem 10.1.** If dense formulas are hard to refute, then the hint problem is hard. -/
def HintsFromDenseFormulas : Prop :=
  ∀ model, ((∀ c : ℕ, RefutationIsHard model 3 dense fun n => n ^ c) → HintsArePolynomiallyHard) ∧
    ∀ δ > (0 : ℝ), RefutationIsHard model 3 dense (fun n => 2 ^ n ^ δ) → HintsAreSubexponentiallyHard

/-- **Proposition 10.2,** in both models. The bound on the level says that `L ≤ 2 ^ (v / 400)`, without rounding. -/
def HintsAtEachLength : Prop :=
  ∃ C > 0, ∃ C' > 0, ∀ model, ∀ᶠ v : ℕ in atTop, ∀ u L : ℕ, C * v ≤ u → u ≤ 2 * C * v → L ^ 400 ≤ 2 ^ v →
    HardToRefute model 3 (2 ^ v) ⌊dense (2 ^ v)⌋₊ (2 ^ (C' * (L + v))) → HintIsHard u L

/-- **Section 5.1.** If sparse formulas need size `2 ^ n ^ σ` to refute, then the hint problem is hard at every exponent
below `2 σ`. -/
def HintsFromSparseFormulas : Prop :=
  ∀ model, ∀ a > (1 / 2 : ℝ), ∀ σ > (1 / 2 : ℝ), RefutationIsHard model 3 (sparse a) (fun n => 2 ^ n ^ σ) →
    ∀ γ < 2 * σ, HintsAreHardAtExponent γ

/-! ## Any width, and any exponent above 1 -/

/-- Attackers of size `2 ^ (log t) ^ β` have advantage at most the inverse of that size. -/
def AtExponent (β : ℝ) : Level := AtSize fun t => 2 ^ ⌊Real.logb 2 t ^ β⌋₊

/-- **Theorem 9.1(a), (b).** Random `k`-SAT with `n ^ (1 + ε)` clauses gives encryption if the hint problem is hard too.
The three cases are polynomial hardness of both, subexponential hardness of both, which also gives an obfuscator, and
subexponential hardness of refutation with quasi-polynomial hardness of the hints. -/
def EncryptionFromRefutationAndHints : Prop :=
  ∀ k, ∀ ε > (0 : ℝ),
    ((∀ c : ℕ, HardInSomeModel k (· ^ (1 + ε)) fun n => n ^ c) →
      HintsArePolynomiallyHard → CCAEncryptionExists Polynomially) ∧
    ∀ δ > (0 : ℝ), HardInSomeModel k (· ^ (1 + ε)) (fun n => 2 ^ n ^ δ) →
      (HintsAreSubexponentiallyHard → SubexponentialConclusion) ∧
      ∀ γ > 1, HintsAreHardAtExponent γ → ∀ β < γ, CCAEncryptionExists (AtExponent β)

/-- **Theorem 9.1(c).** With hardness `2 ^ n ^ σ` for some `σ > 1 / 2`, nothing else has to be assumed. -/
def EncryptionFromAnyWidth : Prop :=
  ∀ k, ∀ ε > (0 : ℝ), ∀ σ > (1 / 2 : ℝ), HardInSomeModel k (· ^ (1 + ε)) (fun n => 2 ^ n ^ σ) →
    ∀ β < 2 * σ, CCAEncryptionExists (AtExponent β)

/-! ## Sparse formulas and MinRank -/

/-- MinRank with `t ^ x` matrices of side `t` and noise of rank `t ^ y` is hard throughout the region `x + 2y > 2`. -/
def MinRankIsHard (level : Level) : Prop :=
  ∀ x y, PlainMinRank.InRegion x y → level fun t S ε => PlainMinRank.minRankAt x y t ≈[S, ε] unif _

/-- **Theorem 11.2.** Each of three hypotheses makes MinRank and LPN hard. The first is that of Theorem 1.2. In the other
two, refutation need only be quasi-polynomially hard, and the rest comes from worst-case 3-SAT or the hint problem. -/
def MinRankFromSparseFormulas : Prop :=
  ∀ model, ∀ a > (1 / 2 : ℝ), ∀ β > (1 : ℝ),
    (∃ σ > β / 2, RefutationIsHard model 3 (sparse a) fun n => 2 ^ n ^ σ) ∨
      (∀ c : ℕ, RefutationIsHard model 3 (sparse a) fun n => 2 ^ Real.logb 2 n ^ c) ∧
        ((∃ σ > β / 2, SatIsHard 3 σ) ∨ ∃ γ > β, HintsAreHardAtExponent γ) →
    MinRankIsHard (AtExponent β) ∧ ConstantNoiseLPNIsHard

/-- **Section 5.2.** Under the hypothesis of Theorem 1.2, one particular scheme is secure against chosen-plaintext
attacks of polynomial size, and its users never see a formula. It is a variant of that of Debris-Alazard, Gaborit, Neveu
and Ruatta, with matrices of side `t` and noise of rank `t ^ y`, for any `0 < y < 1`. No hypothesis is needed for its
correctness (`PlainMinRank.SchemeIsCorrect`) or, when `y` is rational, its running time
(`PlainMinRank.SchemeIsEfficient`). -/
def SchemeFromSparseFormulas : Prop :=
  ∀ model, ∀ a > (1 / 2 : ℝ), ∀ σ > (1 / 2 : ℝ), RefutationIsHard model 3 (sparse a) (fun n => 2 ^ n ^ σ) →
    ∀ y : ℝ, 0 < y → y < 1 → Polynomially fun t => (PlainMinRank.scheme t (PlainMinRank.power t y)).Hides

end RefutingSat
