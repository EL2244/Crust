import CircuitMinimization.Definitions

/-! # Public keys from worst-case circuit minimization: the statements

Theorem 12.2 is the most precise of them. It fixes one scheme and says at which parameters it is secure. The other results on encryption
are deduced from it. -/

noncomputable section
namespace CircuitMinimization
open Complexity Cryptography Filter Real

/-- **Theorem 1.1.** For every γ < 1/2 there is one polynomial-time public-key encryption scheme that is
t^((log log t)^γ)-CCA-secure if, for some c and some δ > 0, no circuit of size N^(1 + δ) solves Gap-MCSP[cn, N^δ]. -/
def EncryptionFromMinimization : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∃ E : PolyTimeScheme,
    ∀ c δ : ℝ, 0 < c → 0 < δ → SecureUnder E γ fun n => MinimizationIsHard n (c * n) δ

/-- In particular, the assumption gives public-key encryption in the usual sense, secure against chosen-ciphertext attacks of every
polynomial size. If it holds only at infinitely many lengths, then so does the conclusion. -/
def EncryptionAgainstEveryPolynomial : Prop :=
  ∀ c δ : ℝ, 0 < c → 0 < δ →
    ((∀ᶠ n : ℕ in atTop, MinimizationIsHard n (c * n) δ) → CCAEncryptionExists Polynomially) ∧
    ((∃ᶠ n : ℕ in atTop, MinimizationIsHard n (c * n) δ) → CCAEncryptionExists InfinitelyOften)

/-- **Theorem 1.1, length by length** (Remark 12.3). For security at the parameter t it is enough that the problem is hard at one length n
of the order log t (log log t)^(1/2 - 3η), where η = (ε - γ)/5 as in Theorem 12.2. So the running time of the scheme is N^o(1). -/
def EncryptionAtEachLength : Prop :=
  ∀ γ ε : ℝ, 0 < γ → γ < ε → ε < 1 / 2 → ∃ E : PolyTimeScheme,
    ∀ c δ : ℝ, 0 < c → 0 < δ → ∀ᶠ t : ℕ in atTop, ∀ n : ℕ,
      let ℓ : ℝ := Nat.log 2 t
      let σ := ℓ * logb 2 ℓ ^ (1 / 2 - 3 * (ε - γ) / 5)
      σ ≤ ⌊c * n⌋₊ → ⌊c * n⌋₊ ≤ 2 * σ → MinimizationIsHard n (c * n) δ → IsSecure E γ t

/-- The assumption implies that learning takes exponential size, more than 2^(δ n/18). The proof uses the assumption for nothing else. -/
def MinimizationMakesLearningHard : Prop :=
  ∀ c δ : ℝ, 0 < c → 0 < δ → ∀ᶠ n : ℕ in atTop, MinimizationIsHard n (c * n) δ → LearningIsHard n (c * n) (δ / 18)

/-- **The dichotomy.** Either circuits with O(n) gates can be learned in size 2^o(n) under every distribution, or the scheme is
secure at infinitely many key sizes. -/
def LearningOrEncryption : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∃ E : PolyTimeScheme,
    (∀ c δ : ℝ, 0 < c → 0 < δ → ∀ᶠ n : ℕ in atTop, Learnable n ⌊c * n⌋₊ ⌊(2 : ℝ) ^ (δ * n)⌋₊) ∨ ∃ᶠ t in atTop, IsSecure E γ t

/-- **Theorem 12.2: encryption from the hardness of learning.** The scheme with the parameter t is secure as soon as circuits of one
size s cannot be learned in size 2^(s/(log s)^(1/2 - ε)). Any s between σ and 2σ will do, where σ is a little below log t √(log log t). -/
def EncryptionFromLearning : Prop :=
  ∀ γ ε : ℝ, 0 < γ → γ < ε → ε < 1 / 2 → ∃ E : PolyTimeScheme, ∀ c : ℕ, ∀ᶠ t : ℕ in atTop, ∀ n s : ℕ,
    let ℓ : ℝ := Nat.log 2 t
    let σ := ℓ * logb 2 ℓ ^ (1 / 2 - 3 * (ε - γ) / 5)
    σ ≤ s → s ≤ 2 * σ → n ≤ s ^ c → ¬Learnable n s (2 ^ ⌊s / logb 2 s ^ (1 / 2 - ε)⌋₊) → IsSecure E γ t

/-- **Theorem 12.4: encryption from a weak pseudorandom function** that has exponential security and, for each key, a circuit of linear size. -/
def EncryptionFromWeakPrf : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∃ E : PolyTimeScheme,
    ∀ c δ : ℝ, 0 < c → 0 < δ → SecureUnder E γ fun n => WeakPrfExists n (c * n) δ

/-- **Theorem 12.5: encryption from the absence of natural proofs** against circuits of some linear size. -/
def EncryptionFromNoNaturalProofs : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∃ E : PolyTimeScheme,
    ∀ c : ℝ, 0 < c → SecureUnder E γ fun n => ¬NaturalPropertyExists n (c * n)

/-- **Corollary 12.6: beyond linear size.** The circuits may have c n (log n)^a gates if a + γ < 1/2. The scheme is secure
under any of the four assumptions. -/
def EncryptionBeyondLinearSize : Prop :=
  ∀ γ a : ℝ, 0 < γ → 0 ≤ a → a + γ < 1 / 2 → ∃ E : PolyTimeScheme, ∀ c δ : ℝ, 0 < c → 0 < δ →
    let s (n : ℕ) : ℝ := c * n * logb 2 n ^ a
    SecureUnder E γ (fun n => MinimizationIsHard n (s n) δ) ∧ SecureUnder E γ (fun n => WeakPrfExists n (s n) δ) ∧
      SecureUnder E γ (fun n => ¬NaturalPropertyExists n (s n)) ∧ SecureUnder E γ fun n => LearningIsHard n (s n) δ

/-- **Section 6: a refutation would be a result in itself.** Suppose that for all c and δ the problem is solved at infinitely many
lengths, or at all large lengths. Then in the same sense there are natural proofs against every linear size. -/
def RefutationGivesNaturalProofs : Prop :=
  ((∀ c δ : ℝ, 0 < c → 0 < δ → ∃ᶠ n : ℕ in atTop, ¬MinimizationIsHard n (c * n) δ) →
    ∀ c : ℝ, 0 < c → ∃ᶠ n : ℕ in atTop, NaturalPropertyExists n (c * n)) ∧
  ((∀ c δ : ℝ, 0 < c → 0 < δ → ∀ᶠ n : ℕ in atTop, ¬MinimizationIsHard n (c * n) δ) →
    ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, NaturalPropertyExists n (c * n))

/-- **Proposition 10.1: every small circuit is a short sum of products.** This needs no assumption. One formula serves all circuits with s gates.
It has at most 2^g products of K lookups, where g = o(s) and K is about log² s. Its pointers have g bits, and every entry of its
tables has a circuit of size 2^g. -/
def CircuitsAreShortSums : Prop :=
  ∀ c : ℕ, 1 ≤ c → ∀ᶠ s : ℕ in atTop, ∀ n ≤ s ^ c,
    let K := 4 ^ ⌈logb 2 (logb 2 s)⌉₊
    let g := ⌊s * logb 2 (logb 2 s) ^ 3 / √(logb 2 s)⌋₊
    ∃ (v ν : ℕ) (F : LookupFormula n v ν K g), v ≤ 80 * c * s * logb 2 s ∧ ν ≤ 2 ^ g ∧
      (∀ i k p, HasCirc (F.entry i k p) (2 ^ g)) ∧ ∀ f : TruthTable n, HasCirc f s → ∃ d, F.value d = f

end CircuitMinimization
