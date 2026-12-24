import GoldreichFromLpn.Definitions

/-!
# Statements

The results of "Goldreich's Generator from Sparse LPN", with the paper's numbers. `Main.lean` says where each is proved.

With `O(n^σ)` samples and the noise rate `n^(-δ)`, sparse LPN is conjectured to be `n^(-Ω(1))`-hard if `1 < σ < k / 2`
and `0 < δ < (k - 2σ) / (k - 2)`. This is the paper's range (3.1), which the theorems do not need to mention. A
negligible advantage is not to be expected of sparse LPN or of Goldreich's generator, since two samples have the same
tuple with inverse-polynomial probability (`AdvantageIsNotNegligible`).
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Filter

/-! ## The theorems (Section 3) -/

/-- **Theorem 3.2: the reduction,** for the predicate of Section 4. One probabilistic polynomial-time algorithm, given
`n`, `m`, the noise rate in binary and `C m` samples, maps sparse LPN samples to outputs of Goldreich's generator on the
same key, and uniform samples to uniform samples. Since `k, K ≤ C ≤ n`, the key is long enough for tuples of distinct
positions. -/
def Reduction : Prop :=
  ∀ k ≥ 2, ∀ r ≥ 1, let K := arity k r; let P : Str K → F2 := predicate k r
    ∃ (C : ℕ) (A : ∀ n m, ℚ → Samples n (C * m) k → Law (Samples n m K)),
    max k K ≤ C ∧ Balanced P ∧ PPT (fun p : ℕ × ℕ × Binary ℚ => A p.1 p.2.1 p.2.2.val) ∧
    ∀ (n m : ℕ) [NeZero n] (η : ℚ), C ≤ n → n ≤ m → 0 ≤ η → η ≤ 1 / C →
      let error : ℝ := C * m * η ^ (r + 1) + 3 * n * Real.exp (-m / n)
      (∀ x, statDist ((lpnSamples k (C * m) η x).bind (A n m η)) (goldreichSamples P m x) ≤ error) ∧
      statDist ((uniformSamples n (C * m) k).bind (A n m η)) (uniformSamples n m K) ≤ error

/-- **Theorem 3.3, the main theorem.** If sparse LPN is hard with `O(n^σ)` samples at an inverse-polynomial noise rate,
then Goldreich's generator with `n^σ` outputs is pseudorandom. -/
def GoldreichFromSparseLpn : Prop :=
  ∀ k ≥ 3, ∀ σ > (1 : ℝ), ∀ δ > (0 : ℝ), ∀ γ > (0 : ℝ), ∃ (K : ℕ) (P : Str K → F2), ∃ C > 0, ∀ ε : ℕ → ℝ,
    SparseLpnHard k (fun n => C * ⌈(n : ℝ) ^ σ⌉₊) (fun n => (n : ℝ) ^ (-δ)) ε →
    GoldreichPseudorandom P (fun n => ⌈(n : ℝ) ^ σ⌉₊) fun n => ε n + (n : ℝ) ^ (-γ)

/-- **Its predicate is explicit:** `predicate k r` serves whenever `δ (r + 1) > σ + γ`. -/
def ExplicitPredicateIsSecure : Prop :=
  ∀ k ≥ 3, ∀ r ≥ (1 : ℕ), ∃ C > 0, ∀ σ > (1 : ℝ), ∀ δ > (0 : ℝ), ∀ γ > (0 : ℝ), σ + γ < δ * (r + 1) → ∀ ε : ℕ → ℝ,
    SparseLpnHard k (fun n => C * ⌈(n : ℝ) ^ σ⌉₊) (fun n => (n : ℝ) ^ (-δ)) ε →
    GoldreichPseudorandom (predicate k r) (fun n => ⌈(n : ℝ) ^ σ⌉₊) fun n => ε n + (n : ℝ) ^ (-γ)

/-! ## The corollaries -/

/-- Sparse LPN with `⌈n^σ⌉` samples is `ε`-hard for some constant `ε < 1`, some number of terms and some
inverse-polynomial noise rate. -/
def SparseLpnAssumption (σ : ℝ) : Prop :=
  ∃ k ≥ 3, ∃ δ > (0 : ℝ), ∃ ε < (1 : ℝ), SparseLpnHard k (fun n => ⌈(n : ℝ) ^ σ⌉₊) (fun n => (n : ℝ) ^ (-δ)) fun _ => ε

/-- At every stretch below `n^σ`, one of our predicates makes Goldreich's generator pseudorandom, with an
inverse-polynomial advantage. -/
def GoldreichIsSecureBelow (σ : ℝ) : Prop :=
  ∀ σ' ∈ Set.Ioo 1 σ, ∀ γ ∈ Set.Ioo 0 ((σ - σ') / 2),
    ∃ k ≥ 3, ∃ r ≥ 1, GoldreichPseudorandom (predicate k r) (fun n => ⌈(n : ℝ) ^ σ'⌉₊) fun n => (n : ℝ) ^ (-γ)

/-- There are collections of generators in NC⁰ with any polynomial stretch and negligible advantage. -/
def LocalGeneratorsOfEveryStretch : Prop :=
  ∀ σ > (1 : ℝ), ∃ m : ℕ → ℕ, (∀ n : ℕ, (n : ℝ) ^ σ ≤ m n) ∧ LocalGeneratorExists m

/-- **Corollary 3.4(a).** A constant bound on the advantage against sparse LPN is enough. -/
def GoldreichFromWeakHardness : Prop := ∀ σ > 1, SparseLpnAssumption σ → GoldreichIsSecureBelow σ

/-- **Corollary 3.4(b).** The same assumption gives local generators with negligible advantage. The theorem of Applebaum
and Kachlon is not among the hypotheses. -/
def LocalGeneratorsFromSparseLpn : Prop := ∀ σ > 1, SparseLpnAssumption σ → LocalGeneratorsOfEveryStretch

/-- **Corollary 3.5.** If sparse LPN stays hard with any polynomial number of samples, given enough terms, then circuits
of depth 3 cannot be learned from uniform examples. -/
def DepthThreeIsHardToLearn : Prop := (∀ σ > 1, SparseLpnAssumption σ) → ¬Learnable depthThree

/-- The key is hard to find from `⌈n^σ⌉` samples, for some number `k > 2σ` of terms and some inverse-polynomial noise
rate. -/
def SearchAssumption (σ : ℝ) : Prop :=
  ∃ k : ℕ, σ < k / 2 ∧ ∃ δ > (0 : ℝ), SparseLpnSearchHard k (fun n => ⌈(n : ℝ) ^ σ⌉₊) fun n => (n : ℝ) ^ (-δ)

/-- **The remark after Corollary 3.5.** Both corollaries hold if the key is merely hard to find. -/
def SearchHardnessIsEnough : Prop :=
  (∀ σ > 1, SearchAssumption σ → GoldreichIsSecureBelow σ ∧ LocalGeneratorsOfEveryStretch) ∧
    ((∀ σ > 1, SearchAssumption σ) → ¬Learnable depthThree)

/-- **The remark after Definition 3.1.** With two samples or more, the advantage is not negligible, unless the noise
rate is negligibly close to 1/2. -/
def AdvantageIsNotNegligible : Prop :=
  ∀ (k : ℕ) (m : ℕ → ℕ) (ε : ℕ → ℝ), (∀ᶠ n in atTop, 2 ≤ m n) →
    (∀ η, (∀ n, η n ∈ Set.Icc 0 1) → SparseLpnHard k m η ε → ∀ᶠ n in atTop, (1 - 2 * η n) ^ 2 / (2 * n ^ k) ≤ ε n) ∧
    ∀ P : Str k → F2, GoldreichPseudorandom P m ε → ∀ᶠ n : ℕ in atTop, 1 / (2 * (n : ℝ) ^ k) ≤ ε n

/-! ## The idea and the predicate (Sections 1, 2 and 4) -/

/-- A local function cannot make rare noise: if a function of `d` uniform bits is ever 1, then it is 1 with probability
at least `2^(-d)`. -/
def LocalNoiseIsNotRare : Prop := ∀ d (f : Str d → F2), (∃ z, f z = 1) → 1 / 2 ^ d ≤ (unif (Str d)).pr (f · = 1)

/-- Without reuse, only a constant function tolerates one error at every input. -/
def ReuseIsNecessary : Prop :=
  ∀ t, ∀ s ≥ 1, ∀ (φ : ReuseMap t s) (g : Str t → F2),
    (∀ v, φ.reuses v = none) → (∀ c, φ.Tolerates 1 g c) → ∀ c, g c = g 0

/-- With reuse, and for equations with two terms, Ambainis's function does (Section 2.2). -/
def FourBitsTolerateOneError : Prop := ∀ c, ∃ φ : ReuseMap 4 1, φ.Tolerates 1 sort c

/-- **Proposition 4.2.** At every input of the vote, some reuse map tolerates `r` errors. -/
def VoteToleratesErrors : Prop :=
  ∀ k ≥ 2, ∀ r ≥ 1, Odd (voters k r) ∧
    ∀ c, ∃ φ : ReuseMap _ (k - 1), φ.Tolerates r (vote (height k r) (voters k r)) c

/-- Of our predicates with `k ≥ 3`, the smallest is that for `k = 3` and `r = 1`. It reads ten billion bits. -/
def SmallestPredicate : Prop :=
  height 3 1 = 8 ∧ voters 3 1 = 26253 ∧ arity 3 1 = 10323099648 ∧ ∀ k ≥ 3, ∀ r ≥ 1, arity 3 1 ≤ arity k r

/-- **Table 1.** For `σ = 1.1` and `γ = 0.05`, the least `r` at each of the four noise rates is `1, 2, 5, 11`. To one
significant digit, the arities for `k = 3` are then `1·10¹⁰`, `9·10¹⁸`, `2·10³²` and `5·10⁴⁶`. -/
def TableOfArities : Prop :=
  (∀ column ∈ ([(0.6, 1), (0.4, 2), (0.2, 5), (0.1, 11)] : List (ℝ × ℕ)),
    IsLeast {r : ℕ | 1 ≤ r ∧ 1.1 + 0.05 < column.1 * (r + 1)} column.2) ∧
  round (arity 3 1 / 10 ^ 10 : ℚ) = 1 ∧ round (arity 3 2 / 10 ^ 18 : ℚ) = 9 ∧
    round (arity 3 5 / 10 ^ 32 : ℚ) = 2 ∧ round (arity 3 11 / 10 ^ 46 : ℚ) = 5

/-! ## Checks on the definitions -/

/-- Hardness is possible: at the noise rate 1/2 it is perfect. -/
def HalfNoiseIsHard : Prop := ∀ k m, SparseLpnHard k m (fun _ => 1 / 2) fun _ => 0

/-- Hardness can fail: if the noise is so rare that `2 n` samples have no error, then Gaussian elimination wins. -/
def RareNoiseIsEasy : Prop :=
  ∀ k, ∀ σ > (1 : ℝ), ∀ δ > (1 : ℝ), ∀ ε < (1 : ℝ),
    ¬SparseLpnHard k (fun n => ⌈(n : ℝ) ^ σ⌉₊) (fun n => (n : ℝ) ^ (-δ)) fun _ => ε

/-- In the range (3.1), the assumption withstands linear tests. Such a test looks at the tuples, with unlimited time,
and outputs the sum of some labels of its choice. Its advantage tends to 0. -/
def LinearTestsFail : Prop :=
  ∀ k C : ℕ, ∀ σ ∈ Set.Ioo (1 : ℝ) (k / 2), ∀ δ ∈ Set.Ioo 0 ((k - 2 * σ) / (k - 2)), ∀ ε > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m ≤ C * ⌈(n : ℝ) ^ σ⌉₊, ∀ chosen : Tuples n m k → Finset (Fin m),
      advantage (fun (G, labels) => .pure (∑ i ∈ chosen G, labels i))
        ((unif (Str n)).bind (lpnSamples k m ((n : ℝ) ^ (-δ)))) (uniformSamples n m k) ≤ ε

/-- Learning is possible in our sense: a single AND of variables can be learned. At the accuracy 3/4, the real task is
to find a lone variable. -/
def ConjunctionsAreLearnable : Prop := Learnable fun n => {f | ∃ S : Finset (Fin n), ∀ z, f z = ∏ i ∈ S, z i}

end GoldreichFromLpn
