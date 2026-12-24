import LinearLength.Definitions

/-!
# The results of the introduction

They are in the paper's order. `EncryptionExists Polynomially` says that some scheme for one bit runs in polynomial time
on Turing machines with fair coins, has negligible decryption error, and leaves circuits of polynomial size a negligible
advantage.
-/

noncomputable section

namespace LinearLength
open Cryptography Filter Finset

/-- **There are `O(N)` equations.** Each unknown of the scheme's lists lies in between `q` and `3 q` triples. -/
def LinearlyManyEquations : Prop :=
  ∀ (η : ℝ) (θ : Directions η), ∀ H ∈ schemeLists θ, ∀ m,
    let q := 2 ^ logq η
    (∀ v ∈ (H m).unknownsOf univ, #((H m).edgesAt v) ∈ Icc q (3 * q)) ∧ (H m).M ≤ q * (H m).N

/-- **Theorem 1.3.** The assumption, at any rational noise rate below `1`, gives public-key encryption. -/
def EncryptionFromAssumption : Prop := ∀ η : ℚ, 0 ≤ η → η < 1 → Assumption η → EncryptionExists Polynomially

/-- **The assumption is false at noise rates below about `1 / 27`** (Section 5.1), because 3LIN is easy on `Hct`. -/
def FalseAtLowNoise : Prop :=
  ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 27 - 1 / 10 ^ 6 →
    (∀ θ : Directions η, ∀ n ≥ n₀ η, Easy (fun m => Hct (blocks θ m)) (nonzero (GF n)) η) ∧ ¬Assumption η

/-- **The constants are huge.** At noise rate `1 / 2`, each unknown lies in at least `q = 2 ^ 330` equations, and a
field element has about `2 ^ 357` bits. -/
def ConstantsAtOneHalf : Prop := logq (1 / 2) = 330 ∧ 2 ^ 356 < n₀ (1 / 2) ∧ n₀ (1 / 2) < 2 ^ 357

/-- **On an expander, any `R` of the equations are linearly independent,** whatever their nonzero coefficients are. -/
def FewEquationsAreIndependent : Prop :=
  ∀ (K : Type) [Field K] (H : Triples) (D : ℕ) (R : ℝ), IsExpander H D R →
    ∀ (c : H.Edge → Fin 3 → Kˣ) (S : Finset H.Edge), #S ≤ R →
      LinearIndependent K fun (e : S) (x : H.Unknown → K) => ∑ i, c e i * x (H.unknown e i)

/-- **The scheme's lists are `(D, N ^ δ)`-expanders.** -/
def ListsExpand : Prop :=
  ∀ (η : ℝ) (θ : Directions η), ∃ δ > (0 : ℝ), ∀ H ∈ schemeLists θ, AreExpanders H (3 * 2 ^ logq η) (· ^ δ)

/-- **If all the coefficients were `1`, the problem would be easy on these very lists** (Section 5). -/
def EasyWithAllOnes : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < 1 → ∀ θ : Directions η, ∀ H ∈ schemeLists θ, ∀ n ≥ n₀ η, Easy H (.pure (1 : GF n)) η

/-- **Corollary 1.4.** Hardness on every family of `(D, N ^ δ)`-expanders gives public-key encryption. -/
def EncryptionFromExpanders : Prop :=
  ∀ η : ℚ, 0 ≤ η → η < 1 → HardOnExpanders η (fun δ N => N ^ δ) → EncryptionExists Polynomially

/-- **The hypothesis of Corollary 1.4 is false at noise rates below `1 / 12`** (Section 5.1). On one family of
expanders, 3LIN is easy over all large fields. -/
def EasyExpandersAtLowNoise : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < 1 / 12 →
    (∃ H D, ∃ δ > (0 : ℝ), AreExpanders H D (· ^ δ) ∧ ∀ᶠ n in atTop, Easy H (nonzero (GF n)) η) ∧
      ¬HardOnExpanders η fun δ N => N ^ δ

/-- **Remark 4.4.** Hardness on every family of `(D, δ N)`-expanders gives a non-uniform scheme. -/
def EncryptionFromLinearExpanders : Prop :=
  ∀ η : ℚ, 0 ≤ η → η < 1 → HardOnExpanders η (fun δ N => δ * N) → NonUniformEncryptionExists

end LinearLength
