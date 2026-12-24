import EitherKEM.Definitions.Assumptions
import EitherKEM.Definitions.Usage
/-!
# What is proved

Each result is one named proposition, numbered as in the paper. The hash function is a random oracle throughout, and a
quantum attacker may query it in superposition.
-/
noncomputable section
namespace EitherKEM
open Classical ShannonKEM.KEM
open OneInstance (ℓB)

/-! ## The main theorem -/

/-- **The claim of the introduction.** A classical attack on one ciphertext of EitherKEM-1 that does better than key
search on AES-128 gives two programs. One finds 248 errors in a random code of length 127488, at a cost of 2^168. The
other solves LWE in 2896 unknowns, at a cost of 2^188. Here T' is her cost, plus about one encryption for each
ciphertext, plus 2^60. -/
def AttackSolvesBoth : Prop :=
  ∀ (X : level1.Implementation) (E : level1.ClassicalAttacker 1),
    level1.T' E.cost 1 / 2 ^ 143 < X.advantage ∅ E.accepts →
    ¬ level1.decoding.IsHard (2 ^ 168) ∧ ¬ level1.LWEIsHard (2 ^ 188)

/-- **Theorem 4.1(a).** If decoding or LWE is classically hard, then no classical attacker does better than key search.
She may be given all the secrets of the other component. -/
def ClassicalSecurity : Prop :=
  ∀ L ∈ levels, ∀ W ∈ L.assumed, ∀ exposed, L.EitherIsHard W exposed →
    ∀ (X : L.Implementation), ∀ J ≤ W.ciphertexts, ∀ E : L.ClassicalAttacker J,
      X.advantage exposed E.accepts ≤ L.T' E.cost J / 2 ^ L.shannon.lam

/-- **Theorem 4.1(b).** If decoding or LWE is hard for quantum computers, then the advantage of a quantum attacker is at
most `2.1 √γ`, where γ is the chance that key search succeeds with her resources.

The programs and the assumption on decoding are those of ShannonKEM's Lean proof. Unlike the paper's, the programs have
no jumps, and the assumption covers somewhat costlier and deeper decoding algorithms. The README has the figures. -/
def QuantumSecurity : Prop :=
  ∀ L ∈ levels, ∀ W ∈ L.assumed, ∀ exposed, ∀ D ≥ 2 ^ 40, L.EitherIsQuantumHard W exposed D →
    ∀ (X : L.Implementation), ∀ J ≤ W.ciphertexts, ∀ E : L.QuantumAttacker J, E.depth ≤ D →
      X.advantage exposed E.accepts ≤ 2.1 * √(L.shannon.keySearch (L.T' E.classicalCost J) E.gates D)

/-- **The next parameter set makes up for the square root.** Up to an added 2^-63, EitherKEM-3 matches quantum key
search on AES-128, and EitherKEM-5 on AES-192. -/
def OneLevelLower : Prop :=
  ∀ L lower, (L, lower) ∈ [(level3, level1), (level5, level3)] →
    ∀ W ∈ L.assumed, ∀ exposed, ∀ D ≥ 2 ^ 40, L.EitherIsQuantumHard W exposed D →
    ∀ (X : L.Implementation), ∀ J ≤ W.ciphertexts, ∀ E : L.QuantumAttacker J, E.depth ≤ D →
      X.advantage exposed E.accepts ≤ lower.shannon.keySearch (L.T' E.classicalCost J) E.gates D + 1 / 2 ^ 63

/-! ## The scheme is small, and it works -/

/-- The bytes of a public key and of a ciphertext, and by how many percent their total exceeds that of ShannonKEM. -/
def Level.HasSizes (L : Level) (publicKey ciphertext percent : ℕ) : Prop :=
  let shannon := Fintype.card L.code.KeyPosition + Fintype.card L.code.CiphertextPosition
  Fintype.card L.KeyPosition = 8 * publicKey ∧ Fintype.card L.CiphertextPosition = 8 * ciphertext ∧
    |(100 * 8 * (publicKey + ciphertext) / shannon : ℝ) - (100 + percent)| < 1 / 2

/-- **Table 1.** -/
def Sizes : Prop :=
  level1.HasSizes 749264 703147 12 ∧ level3.HasSizes 1649232 1489652 8 ∧ level5.HasSizes 3078864 2870276 6

/-- **Lemma 7.3.** One failure bound holds for every matrix, every key and every message of the LWE component. -/
def NoKeyIsUnlucky : Prop :=
  ∀ L ∈ levels, ∀ (A : L.SquareMatrix) (e : Fin L.ℓA → L.SecretVector), (∀ i, e i ∈ L.lwe.Ω) → ∀ μ,
    (unif (Fin ℓB → L.SampleCoins)).pr (fun r => L.decode e (L.body A (L.syndromes A e) (L.sample ∘ r) μ) ≠ μ) ≤ L.δ₂

/-- EitherKEM fails no more often than its components. Seeds, salts and messages are fixed and the hash function is
drawn, so this is the bound on average over the keys. -/
def RarelyFails : Prop :=
  ∀ L ∈ levels, ∀ (X : L.Implementation) σ x, (unif L.Hash).pr (¬ X.eitherKEM.Agrees · σ x) ≤ L.δ₁ + L.δ₂

/-! ## The two steps of the proof

These are variants of the paper's two theorems, with larger allowances and error terms, which the main theorem can
afford. In print, running the other component costs 2^37 or 2^45, the setup costs 2^50, and the error terms have no
square roots. -/

/-- **Theorem 10.4, for i = 1.** An attacker on EitherKEM gives one on ShannonKEM, in ShannonKEM's own game, with about
half the advantage. ShannonKEM's theorems charge it `h` for a hash query and `c` for a decapsulation query. -/
def ReducesToShannonKEM : Prop :=
  ∀ L ∈ levels, ∀ (X : L.Implementation) exposed, Part.shannon ∉ exposed → ∀ J ≤ 2 ^ 20, ∀ E : L.QuantumAttacker J,
    ∀ h ≤ hashGates, ∀ c,
    ∃ B : QuantumProgram (queries L.code L.code.CiphertextPosition Unit h c) (L.code.Challenge J) Unit,
      (usage B).Stages (usage E) J (9 * L.d / 16) (2 ^ 19) ∧
      X.advantage exposed E.accepts ≤
        2 * X.shannon.advantage (h := h) (d := c) B.accepts + (usage E).combinerError L.κ J L.δ₁

/-- **Theorem 10.4, for i = 2.** She also gives an attacker on the LWE component. Most of its extra work is
ShannonKEM's message decoder. -/
def ReducesToLWEComponent : Prop :=
  ∀ L ∈ levels, ∀ (X : L.Implementation) exposed, Part.lwe ∉ exposed → ∀ J ≤ 2 ^ 20, ∀ E : L.QuantumAttacker J,
    ∃ B : L.LWEAttacker J, (usage B).Stages (usage E) J (514 * L.d) (L.d / 2 ^ 17) ∧
      X.advantage exposed E.accepts ≤ 2 * X.lweAdvantage B + (usage E).combinerError L.κ J L.δ₂

/-- **Theorem 11.5.** The LWE component is secure if LWE is hard. Against an attacker without quantum gates, classical
hardness is enough. -/
def LWEComponentIsSecure : Prop :=
  ∀ L ∈ levels, ∀ (X : L.Implementation), ∀ J ≤ 2 ^ 20, ∀ (B : L.LWEAttacker J) (W : ℕ), 0 < W → W ≤ L.lwe.Wmax →
    L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W) → X.lweAdvantage B ≤ L.lweBound (usage B) J W

end EitherKEM
