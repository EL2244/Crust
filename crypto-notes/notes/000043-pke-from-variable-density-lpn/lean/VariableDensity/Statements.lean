import Shared.Cryptography.Definitions.KeyAgreement
import VariableDensity.Definitions

/-! # Variable-density LPN implies public-key encryption: the statements -/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Filter Topology

/-! ## The title -/

/-- **Variable-density LPN implies public-key encryption,** and with it key agreement. Both are meant in the textbook
sense: the parties are Turing machines that run in polynomial time, errors are negligible, and circuits of polynomial size
have negligible advantage. In the proof the scheme is `S_N`, with its secrets drawn to within a negligible error. -/
def GivesPublicKeys : Prop := VariableDensityLPN → EncryptionExists Polynomially ∧ KeyAgreementExists Polynomially

/-! ## The scheme (Lemma 3.4) -/

/-- Three fixed programs carry out key generation, encryption and decryption in expected time `N ^ (3 + o(1))`. -/
def SchemeIsFast : Prop := ∃ (gen enc dec : WordRAM.Machine) (T : ℕ → ℕ),
  (∀ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, T N ≤ (N : ℝ) ^ (3 + δ)) ∧
  ∀ N, Draws gen [N] ((scheme N).gen.map write) (T N) ∧
    (∀ pk m, Draws enc (N :: write (pk, m)) (((scheme N).enc pk m).map write) (T N)) ∧
    ∀ (v : SecretKey N) c, Draws dec (N :: write (v, c)) (.pure (write (decrypt v c))) (T N)

/-- Decryption fails with probability at most `2 ^ (-N / 4)`, over the coins of key generation and encryption. -/
def SchemeIsCorrect : Prop := ∀ N : ℕ, (scheme N).Correct (2 ^ (-(N : ℝ) / 4))

/-- The scheme is nearly as secure as LPN with its weight and noise rate is hard. -/
def SecurityFromLPN : Prop := ∀ N : ℕ, 4 ≤ N → ∀ L, 3 * lg N ≤ L →
  LPNIsHard N (h₀ N) (η₀ N) L → SchemeIsSecure N (L - 2 * lg N)

/-! ## The reduction (Proposition 3.6) -/

/-- `LPN(N, h, η)` is `2 ^ L`-hard for all weights `h ∈ [N ^ γ, N / 2]` and all noise rates `η ∈ [N ^ (γ - 1/2), 1/2]`. -/
def LPNIsHardInRange (γ : ℝ) (N : ℕ) (L : ℝ) : Prop :=
  ∀ (h : ℕ) (η : ℝ), (N : ℝ) ^ γ ≤ h → 2 * h ≤ N → (N : ℝ) ^ (γ - 1 / 2) ≤ η → η ≤ 1 / 2 → LPNIsHard N h η L

/-- The functions `F_{w,D}` and exponents `L` from which the reduction makes rows of length `N = 2 ^ s`. -/
structure Admissible (γ s : ℝ) (w D : ℕ) (L : ℝ) : Prop where
  width : s ≤ w ∧ w ≤ γ ^ 2 * s ^ 2 / (200 * lg s ^ 3)
  depth : s / 2 ≤ D
  exponent : 3 * s ≤ L ∧ L ≤ s ^ 2

/-- **Proposition 3.6.** LPN with a sparse secret and low noise is as hard as the function, up to a factor `N ^ 3`. The two
bounds on `w` already force `N` to be large enough in terms of `γ`. -/
def ReductionToLPN : Prop := ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∀ N : ℕ, 4 ≤ N → ∀ (w D : ℕ) (L : ℝ),
  Admissible γ (lg N) w D L → IsPseudorandom w D L → LPNIsHardInRange γ N (L - 3 * lg N)

/-! ## The theorem (Theorems 1.1 and 3.5) -/

/-- The exponent `log² N / (log log N)³`. -/
def securityExponent (N : ℕ) : ℝ := lg N ^ 2 / lg (lg N) ^ 3

/-- **Theorem 3.5, for LPN.** With a sparse secret and low noise, LPN has quasi-polynomial hardness. -/
def HardnessOfLPN : Prop := VariableDensityLPN → ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
  ∃ ε' > (0 : ℝ), ∀ᶠ N : ℕ in atTop, LPNIsHardInRange γ N (ε' * securityExponent N)

/-- **Theorem 1.1, and Theorem 3.5 for the scheme.** The scheme is fast and correct. Under the assumption, LPN with its
parameters is `2 ^ L`-hard and the scheme is `2 ^ L`-secure, with `L = Ω(log² N / (log log N)³)`. It is just as secure
against chosen plaintexts, where the attacker picks the two messages after seeing the public key. -/
def MainTheorem : Prop := SchemeIsFast ∧ SchemeIsCorrect ∧ (VariableDensityLPN → ∃ ε' > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
  let L := ε' * securityExponent N
  LPNIsHard N (h₀ N) (η₀ N) L ∧ SchemeIsSecure N L ∧ (scheme N).CPA (size L) (2 ^ (-L)))

/-! ## Less hardness, and less security (Sections 1 and 3.3) -/

/-- The conclusion of the next two statements: the scheme and its LPN problem resist every polynomial size `N ^ c`, and
public-key encryption exists. -/
def PolynomialSecurity : Prop :=
  (∀ c : ℝ, ∀ᶠ N : ℕ in atTop, LPNIsHard N (h₀ N) (η₀ N) (c * lg N) ∧ SchemeIsSecure N (c * lg N)) ∧
  EncryptionExists Polynomially

/-- For that conclusion, the exponent `ε n` in the assumption can be lowered to `ω(√(n log³ n))`. -/
def LessHardnessSuffices : Prop := ∀ L : ℕ → ℝ,
  Tendsto (fun n : ℕ => L n / √(n * lg n ^ 3)) atTop atTop → FunctionHasHardness L → PolynomialSecurity

/-- In particular, hardness `2 ^ n ^ 0.51` is enough. Read backwards: if circuits of polynomial size solved this kind of LPN,
then circuits of subexponential size would break the function for infinitely many `n`. -/
def SubexponentialHardnessSuffices : Prop := FunctionHasHardness (fun n => (n : ℝ) ^ (51 / 100 : ℝ)) → PolynomialSecurity

/-! ## The exact bound, and how large `N` has to be (end of Section 3.3) -/

/-- Proposition 3.6 at `γ = 1/5`, followed by Lemma 3.4: the scheme is as secure as the function, up to a factor `N ^ 5`.
The lemma needs `3 log N ≤ L - 3 log N`. -/
def ExactSecurity : Prop := ∀ N : ℕ, 4 ≤ N → ∀ (w D : ℕ) (L : ℝ),
  Admissible (1 / 5) (lg N) w D L → 6 * lg N ≤ L → IsPseudorandom w D L → SchemeIsSecure N (L - 5 * lg N)

/-- Let the function have at most `w` bits of security, so that `L ≤ w`. Then the exact bound exceeds the running time
`N ^ 3` only if `log N` is above `2 ^ 30`. -/
def OnlyAtImmenseSizes : Prop := ∀ (N w D : ℕ) (L : ℝ),
  Admissible (1 / 5) (lg N) w D L → L ≤ w → 3 * lg N < L - 5 * lg N → 2 ^ 30 < lg N

/-! ## The assumption follows from the conjecture of Boyle et al. (Section 3.1) -/

/-- Their candidate is a parity of conjunctions of the bits of `x + k`. It has the same samples as `F`. -/
def SameAsTheirCandidate : Prop := ∀ w D q : ℕ,
  samples w D q = (unif (Strings w D)).bind fun k => examples q fun x : Strings w D => ∑ j, ∑ i, ∏ b, (x j i b + k j i b)

/-- A hypothesis: their Conjecture 6.3, read for circuits that are given samples of `F`. For suitable constants of
proportionality, an attacker with `2 ^ D` samples and `t` gates has advantage `O(t / 2 ^ n)`. -/
def FirstConjecture : Prop := ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
  samples ⌈c₁ * n⌉₊ ⌈c₂ * n⌉₊ (2 ^ ⌈c₂ * n⌉₊) ≈[t, C * t / 2 ^ n] unif _

/-- A hypothesis: the same conjecture for circuits that are given the matrix of runs in place of the strings. This is
how Boyle et al. put it, in their Definition 6.1. The paper treats only the form above. -/
def FirstConjectureForMatrices : Prop := ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
  (matrixProblem ⌈c₁ * n⌉₊ ⌈c₂ * n⌉₊ (2 ^ ⌈c₂ * n⌉₊)).DecisionHard t (C * t / 2 ^ n)

/-- A hypothesis: the conjecture of their Section 2.3. For `w = D = n`, every attacker of size `2 ^ o(n)` has advantage
`2 ^ (-Ω(n))`. The constant in this exponent may depend on the attacker. -/
def SecondConjecture : Prop := ∀ (S : ℕ → ℕ) (A : ∀ n, (Fin (S n) → Strings n n × F2) → F2),
  Tendsto (fun n : ℕ => lg (S n) / n) atTop (𝓝 0) → (∀ n, HasCirc (A n) (S n)) →
  ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, |(samples n n (S n)).pr (A n · = 1) - (unif _).pr (A n · = 1)| ≤ 2 ^ (-δ * n)

/-- **Each form of the conjecture gives the assumption.** -/
def ConjectureSuffices : Prop := FirstConjecture ∨ FirstConjectureForMatrices ∨ SecondConjecture → VariableDensityLPN

end VariableDensity
