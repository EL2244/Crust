import NoQuantumKEM.Definitions.BlackBox
import NoQuantumKEM.Definitions.Variants

/-!
# The results of the paper

Each constant `C` is absolute: it is chosen before the oracle's domain and range, the scheme and all the parameters.
-/

noncomputable section
namespace NoQuantumKEM
open Shared Shared.Quantum
open Cryptography (Negligible QueryAlg)
open Fintype (card)
open Real (logb)

/-! ## The attack -/

/-- **Theorem 1.1.** Take any KEM with a classical public key, in which the algorithms, the secret key and the
ciphertext may be quantum. Let the keys have length `S`, and let `enc` and `dec` make `n` queries. Then an eavesdropper
with polynomially many queries finds the encapsulated key nearly as often as the holder of the secret key does. For
constant `δ` she makes `O(n⁴⁸⁰ S⁸⁴)` queries.

The keys can have any length if the queries of `gen` are bounded instead (see `HasSize`). -/
def MainTheorem : Prop :=
  ∃ C : ℝ, ∀ (X Y : Register) [AddCommGroup Y] (M : KEM X Y) (S n : ℕ) (δ : ℝ),
    1 ≤ S → 1 ≤ n → M.HasSize S n → 0 < δ → δ ≤ 1 →
    ∃ eve : M.Eavesdropper,
      (∀ pk, (eve pk).queries ≤ C * n ^ 480 * (S + logb 2 (1 / δ)) ^ 84 / δ ^ 406) ∧
      M.completeness - δ ≤ M.success eve

/-- **Equation (10.1).** Most of those queries are classical. -/
def QueryCount : Prop :=
  ∃ C : ℝ, ∀ (X Y : Register) [AddCommGroup Y] (M : KEM X Y) (S n : ℕ) (δ : ℝ),
    1 ≤ S → 1 ≤ n → M.HasSize S n → 0 < δ → δ ≤ 1 →
    ∃ eve : M.PublicKey → TwoPhase X Y M.Ciphertext M.Key,
      (∀ pk, (eve pk).QueriesAtMost
        (classical := C * n ^ 480 * (S + logb 2 (1 / δ)) ^ 84 / δ ^ 406)
        (quantum := C * n ^ 96 * (S + logb 2 (1 / δ)) ^ 16 / δ ^ 80)) ∧
      M.completeness - δ ≤ M.twoPhaseSuccess eve

/-- **Theorem 12.1.** If both keys are classical and have `S` bits in total, then `O(n⁷ S⁴)` queries suffice for
constant `δ`. -/
def ClassicalKeys : Prop :=
  ∃ C : ℝ, ∀ (X Y : Register) [AddCommGroup Y] (M : ClassicalKeyKEM X Y) (S n : ℕ) (δ : ℝ),
    1 ≤ S → card (M.PublicKey × M.SecretKey) ≤ 2 ^ S →
    1 ≤ n → (∀ pk sk, (M.enc pk).queries + (M.dec sk).queries ≤ n) → 0 < δ → δ ≤ 1 →
    ∃ eve : M.PublicKey → TwoPhase X Y M.Ciphertext M.Key,
      (∀ pk, (eve pk).QueriesAtMost (classical := C * n ^ 7 * (S + logb 2 (1 / δ)) ^ 4 / δ ^ 8) (quantum := n)) ∧
      M.completeness - δ ≤ M.success eve

/-! ## Consequences for encryption -/

/-- **Corollary 11.2(a).** In the quantum random oracle model, no efficient scheme with a classical public key is
IND-CPA secure against adversaries with polynomially many queries. The adversary guesses the plaintext as often as it
is decrypted, up to any inverse polynomial `1 / P`. Keys of any length are allowed (see `SizeAtMost`), so this includes
the conjecture of Li, Li, Li and Liu. -/
def NoEncryptionFromRandomOracle : Prop :=
  ∀ (X Y : ℕ → Register) [∀ κ, AddCommGroup (Y κ)] (scheme : ∀ κ, Encryption (X κ × Y κ)) (P : ℕ → ℕ),
    Efficient scheme → PolyBounded P →
    ∃ A : ∀ κ, QueryChannel (X κ × Y κ) (scheme κ).Challenge Bool, PolyBounded (fun κ => (A κ).queries) ∧
      ∀ κ, 0 < P κ →
        (unif (X κ → Y κ)).ex (fun H => (scheme κ).correctness (standardOracle H)) - 1 / P κ ≤
          (unif (X κ → Y κ)).ex fun H => (scheme κ).guessProb (standardOracle H) ((A κ).run (standardOracle H))

/-- **Corollary 11.2(a), for classical ciphertexts.** If the public key and the ciphertext are strings of polynomial
length, then the adversary can be classical, and even deterministic. -/
def ClassicalAttackOnClassicalCiphertexts : Prop :=
  ∀ (X Y : ℕ → Register) [∀ κ, AddCommGroup (Y κ)] (scheme : ∀ κ, Encryption (X κ × Y κ)) (P length : ℕ → ℕ),
    Efficient scheme → PolyBounded P → (∀ κ H, (scheme κ).HasClassicalCiphertexts (standardOracle H)) →
    PolyBounded length → (∀ κ, card (scheme κ).Challenge ≤ 2 ^ length κ) →
    ∃ (A : ∀ κ, (scheme κ).Challenge → QueryAlg (X κ) (Y κ) Bool) (q : ℕ → ℕ),
      PolyBounded q ∧ (∀ κ c, (A κ c).AtMost (q κ)) ∧
      ∀ κ, 0 < P κ →
        (unif (X κ → Y κ)).ex (fun H => (scheme κ).correctness (standardOracle H)) - 1 / P κ ≤
          (unif (X κ → Y κ)).ex fun H => (scheme κ).classicalGuessProb (standardOracle H) fun c => (A κ c).run H

/-- **The end of the proof of Corollary 11.2(a).** Let both messages be strings and the encapsulated key one bit, and
let `t` bound all sizes. Alice's secret key may be quantum. Then a classical eavesdropper with polynomially many
queries finds Bob's bit as often as Alice does, up to `1 / t`. -/
def ClassicalEavesdropper : Prop :=
  ∃ q : ℕ → ℕ, PolyBounded q ∧ ∀ (X Y : Register) [AddCommGroup Y] (M : KEM X Y) (t : ℕ),
    1 ≤ t → M.HasSize t t → M.Key = ⟨Bool⟩ → M.HasClassicalCiphertexts → card (M.PublicKey × M.Ciphertext) ≤ 2 ^ t →
    ∃ eve : M.PublicKey → M.Ciphertext → QueryAlg X Y M.Key,
      (∀ pk c, (eve pk c).AtMost (q t)) ∧ M.completeness - 1 / t ≤ M.classicalSuccess eve

/-- **The proof of Corollary 11.2(b).** Against polynomially many queries, a random permutation is one-way but gives no
secure encryption. Each inverter fails for almost every permutation, whereas each scheme has an adversary that wins for
a positive fraction of them. So even for an inverter that runs this adversary, there is a permutation with which
she wins and it fails. -/
def OracleSeparation : Prop :=
  (∀ (L : ℕ → ℕ) (I : ∀ κ, QueryChannel (QueryUpTo (L κ)) (BitString κ) (BitString κ)),
    PolyBounded (fun κ => (I κ).queries) →
    ∀ᵐ F ∂randomPermutation, Negligible fun κ => findsPreimage (I κ) (oracleOf F) F) ∧
  ∀ (L : ℕ → ℕ) (scheme : ∀ κ, Encryption (QueryUpTo (L κ))), IsConstruction (allowed := IsPermutation) scheme →
    ∃ (c : ℕ) (A : ∀ κ, QueryChannel (QueryUpTo (L κ)) (scheme κ).Challenge Bool),
      PolyBounded (fun κ => (A κ).queries) ∧
      0 < randomPermutation {F | Breaks scheme F c fun κ => (A κ).run (oracleOf F)}

/-- **Corollary 11.2(b).** Encryption with a classical public key has no quantum fully black-box construction from
one-way functions, or even from one-way permutations. -/
def NoBlackBoxConstruction : Prop :=
  ∀ (L : ℕ → ℕ) (scheme : ∀ κ, Encryption (QueryUpTo (L κ))),
    ¬IsBlackBoxConstruction (allowed := fun _ => True) scheme ∧
    ¬IsBlackBoxConstruction (allowed := IsPermutation) scheme

/-- **The last sentence of Section 11.** It does not help if the reduction can rewind the adversary. -/
def NoRewindingConstruction : Prop :=
  ∀ (L : ℕ → ℕ) (scheme : ∀ κ, Encryption (QueryUpTo (L κ))),
    ¬IsRewindingConstruction (allowed := fun _ => True) scheme ∧
    ¬IsRewindingConstruction (allowed := IsPermutation) scheme

/-! ## The walk, and a remark -/

/-- **Proposition 7.1**, the heart of the attack. A test makes `n` queries and takes a witness of at most `k` qubits.
Suppose that for a fraction `2⁻ᵏ` of the oracles, some witness passes with probability `v`. Divide the points into `J`
blocks. Then an algorithm with `2²⁷ J⁸` queries to a uniform oracle `U` outputs a set `I` of blocks, invented values for
them, and a witness. On average `I` is at most a fraction `3 ε` of the blocks, and the witness passes with probability
`v - 3 ε` for the oracle that has the invented values on `I` and those of `U` elsewhere.

The paper also fixes a partial table. We leave it out, since it can be built into the test. -/
def Walk : Prop :=
  ∀ (X Y Witness : Register) [AddCommGroup Y] (test : QueryChannel (X × Y) Witness Bool)
    (n k J : ℕ) (ε v : ℝ) (block : X → Fin J),
    1 ≤ n → test.queries ≤ n → 1 ≤ k → card Witness ≤ 2 ^ k → 0 < ε → ε ≤ 1 / 2 → 64 * n ^ 2 * k ^ 2 / ε ^ 5 ≤ J →
    1 / 2 ^ k ≤ (unif (X → Y)).pr (fun U => ∃ τ, IsDensity τ ∧ v ≤ test.prob (standardOracle U) τ (· = true)) →
    ∃ A : QueryChannel (X × Y) Unit ((Finset (Fin J) × (X → Y)) × Witness),
      A.queries ≤ 2 ^ 27 * J ^ 8 ∧
      (unif (X → Y)).ex (fun U => ∑ I, ∑ invented, probOf A (standardOracle U) (I, invented) * I.card) ≤ 3 * ε * J ∧
      v - 3 * ε ≤ (unif (X → Y)).ex fun U => ∑ I, ∑ invented,
        test.prob (standardOracle fun x => if block x ∈ I then invented x else U x)
          (stateWith A (standardOracle U) (I, invented)) (· = true)

/-- **Remark 10.1.** An eavesdropper who fails with probability `η` can pass the ciphertext on, so that she and the
holder of the secret key both output the encapsulated key with probability at least the completeness minus `2 √η`. -/
def GentleEavesdropper : Prop :=
  ∀ (X Y : Register) [AddCommGroup Y] (M : KEM X Y) (eve : M.Eavesdropper),
    ∃ tap, M.completeness - 2 * √(1 - M.success eve) ≤ M.allAgree tap ∧ ∀ pk, (tap pk).queries ≤ 2 * (eve pk).queries

end NoQuantumKEM
