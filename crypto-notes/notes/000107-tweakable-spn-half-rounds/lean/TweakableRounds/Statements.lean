import TweakableRounds.Definitions

/-!
# The results

Throughout, `r` is the number of rounds, `w` the number of blocks, `q` the number of cipher queries, and `p` the number of
queries to each S-box.
-/

noncomputable section
namespace TweakableRounds.Statements
open Complexity Cryptography Equiv

/-! ## The introduction -/

/-- **Theorem 1.1.** With independent `δ`-super blockwise universal layers, and ε = w (p + w q) δ, the network of `r` rounds has
multi-user advantage at most 64 r q (4ε)ʳ. -/
def Main : Prop :=
  ∀ (X Tw : Type) [Finite X] [Finite Tw] (w r q p : ℕ) (δ : ℝ) (layer : Fin (r + 1) → Law (Layer Tw X w)),
    1 ≤ w → 1 ≤ r → 0 ≤ δ → (∀ i, SuperUniversal δ (layer i)) →
    let ε : ℝ := w * (p + w * q) * δ
    (r + 1) ^ 2 * w * ε ≤ 1 / 4 → Secure (Law.pi layer) network q p (64 * r * q * (4 * ε) ^ r)

/-- **Cogliati and Lee's conjecture.** For fixed `r` and `w`, δ = O(1/N) and `p = q`, the advantage is O(qʳ⁺¹/Nʳ). So `r` rounds
tolerate about N^(r/(r+1)) queries. -/
def Conjecture : Prop :=
  ∀ (w r : ℕ) (c : ℝ), 1 ≤ w → 1 ≤ r → ∃ C : ℝ,
    ∀ (X Tw : Type) [Finite X] [Nonempty X] [Finite Tw] (layer : Fin (r + 1) → Law (Layer Tw X w)) (q : ℕ),
      (∀ i, SuperUniversal (c / Nat.card X) (layer i)) →
      Secure (Law.pi layer) network q q (C * q ^ (r + 1) / Nat.card X ^ r)

/-- **The example on the front page,** from Table 1. For 256 blocks of 128 bits and δ = (w + 1)/(N - w), four rounds keep the
advantage at most 1/2 for 2⁷⁹ queries. -/
def FourRounds : Prop :=
  ∀ (X Tw : Type) [Finite X] [Finite Tw] (layer : Fin (4 + 1) → Law (Layer Tw X 256)), Nat.card X = 2 ^ 128 →
    (∀ i, SuperUniversal ((256 + 1) / (2 ^ 128 - 256)) (layer i)) → Secure (Law.pi layer) network (2 ^ 79) (2 ^ 79) (1 / 2)

/-- **A further round never hurts** (the caption of Table 1). Its layer has an independent key and need not be universal. -/
def FurtherRound : Prop :=
  ∀ (X Tw : Type) [Finite X] [Finite Tw] (w r q p : ℕ) (bound : ℝ) (layer : Fin (r + 2) → Law (Layer Tw X w)),
    Secure (Law.pi (Fin.init layer)) network q p bound → Secure (Law.pi layer) network q p bound

/-- **The two rows of Table 1** that come from Theorem 1.1, as pairs of a number of rounds and a value of log₂ `q`. -/
def Table : Prop :=
  (∀ entry ∈ [(2, 76.9), (3, 87.3), (4, 93.6), (5, 97.9), (6, 100.9), (8, 104.9), (10, 107.5)], Reaches 4 entry.1 entry.2) ∧
  (∀ entry ∈ [(2, 65.3), (3, 74.3), (4, 79.7), (5, 83.4), (6, 86.0), (8, 87.9), (10, 87.9)], Reaches 256 entry.1 entry.2)

/-- **The S-boxes may be a block cipher under `r` secret keys** (Section 1). The bound is that of Theorem 1.1 with `p = 0`, plus the
advantages against the block cipher of `r` reductions, each of which makes at most `w q` queries. -/
def SecretSBoxes : Prop :=
  ∀ (X Tw : Type) [Finite X] [Finite Tw] (w r q : ℕ) (δ : ℝ) (layer : Fin (r + 1) → Law (Layer Tw X w)) (E : Law (Perm X))
    (D : Law (QueryAlg (Tw × Bool × (Fin w → X)) (Fin w → X) Bool)),
    1 ≤ w → 1 ≤ r → 0 ≤ δ → (∀ i, SuperUniversal δ (layer i)) → (∀ A ∈ D.support, A.AtMost q) →
    let ε : ℝ := w * (w * q) * δ
    let B := reduction (Law.pi layer) networkProgram E D
    (r + 1) ^ 2 * w * ε ≤ 1 / 4 →
      (∀ i, ∀ A ∈ (B i).support, A.AtMost (w * q)) ∧
      randomizedAdvantage D (withBlockCipher (Law.pi layer) network E) (idealCipher Tw _) ≤
        ∑ i, sprpAdvantage E (B i) + 64 * r * q * (4 * ε) ^ r

/-! ## Layers whose keys need not be independent -/

/-- **Theorem 5.4.** The network is almost as likely as an ideal cipher to agree with any given transcript. -/
def EveryTranscript : Prop :=
  ∀ (X Tw : Type) [Finite X] [Finite Tw] (w r q p : ℕ) (δ : ℝ) (layers : Law (Fin (r + 1) → Layer Tw X w)),
    1 ≤ w → 1 ≤ r → 0 ≤ δ → Forward δ layers → Backward δ layers →
    let ε : ℝ := w * (p + w * q) * δ
    (r + 1) ^ 2 * w * ε ≤ 1 / 4 → PointwiseClose layers network q p (64 * r * q * (4 * ε) ^ r)

/-- **Corollary 5.5.** The same bound holds for the advantage, with any number of users. -/
def General : Prop :=
  ∀ (X Tw : Type) [Finite X] [Finite Tw] (w r q p : ℕ) (δ : ℝ) (layers : Law (Fin (r + 1) → Layer Tw X w)),
    1 ≤ w → 1 ≤ r → 0 ≤ δ → Forward δ layers → Backward δ layers →
    let ε : ℝ := w * (p + w * q) * δ
    (r + 1) ^ 2 * w * ε ≤ 1 / 4 → Secure layers network q p (64 * r * q * (4 * ε) ^ r)

/-! ## Ciphers on one block -/

/-- **Corollary 11.1,** on the tweakable Even–Mansour cipher. -/
def EvenMansour : Prop :=
  ∀ (Tw : Type) [Finite Tw] (n r q p : ℕ) (δ : ℝ) (H : Law (Tw → Str n)),
    1 ≤ r → 0 ≤ δ → XorUniversal δ H → AlmostUniform δ H → (r + 1) ^ 2 * (p + q) * δ ≤ 1 / 4 →
    Secure (H.iid (Fin r)) cascade q p (64 * r * q * (4 * (p + q) * δ) ^ r)

/-- **Corollary 11.2,** on cascaded LRW2. The paper bounds each of the `r` terms of the sum by η. -/
def LRW2 : Prop :=
  ∀ (Tw : Type) [Finite Tw] (n r q : ℕ) (δ : ℝ) (H : Law (Tw → Str n)) (E : Law (Perm (Str n)))
    (D : Law (QueryAlg (Tw × Bool × Str n) (Str n) Bool)),
    1 ≤ r → XorUniversal δ H → 1 / 2 ^ n ≤ δ → (r + 1) ^ 2 * q * δ ≤ 1 / 4 → (∀ A ∈ D.support, A.AtMost q) →
    let B := reduction (H.iid (Fin r)) cascadeProgram E D
    (∀ i, ∀ A ∈ (B i).support, A.AtMost q) ∧
    randomizedAdvantage D (withBlockCipher (H.iid (Fin r)) cascade E) (idealCipher Tw _) ≤
      ∑ i, sprpAdvantage E (B i) + 64 * r * q * (4 * q * δ) ^ r

/-- **Corollary 11.3,** on cascaded LRW1 with `r + 2` independent uniform permutations. -/
def LRW1 : Prop :=
  ∀ n r q : ℕ, 1 ≤ r → (r + 1) ^ 2 * q ≤ (2 ^ n - 1 : ℝ) / 4 →
    QueryIndist q (64 * r * q * (4 * q / (2 ^ n - 1)) ^ r)
      (law fun P : Fin (r + 2) → Perm (Str n) => access (cascadedLRW1 P)) (idealCipher (Str n) (Str n))

/-! ## The two reductions again, with running times -/

/-- **The S-boxes may be a secure block cipher** (Section 1). Let it be a strong pseudorandom permutation, with advantage at most η
against `w q` queries and time `t` plus the overhead. Then the advantage against the network in time `t` is at most r η above the
bound of Theorem 1.1 with `p = 0`. -/
def SecretSBoxesTimed : Prop :=
  ∀ (Tw : Type) [Finite Tw] [Bits Tw] (n w r q t ℓ e : ℕ) (δ η : ℝ) (layer : Fin (r + 1) → Law (Layer Tw (Str n) w))
    (E : Law (Perm (Str n))),
    1 ≤ w → 1 ≤ r → 0 ≤ δ → (∀ i, SuperUniversal δ (layer i)) →
    (∀ i, ∀ T ∈ (layer i).support, HasCirc (access T) ℓ) → (∀ π ∈ E.support, HasCirc (bothWays π) e) →
    TimedIndist (w * q) (t + overhead n w r q ℓ e) η (E.map bothWays) (idealPermutation _) →
    let ε : ℝ := w * (w * q) * δ
    (r + 1) ^ 2 * w * ε ≤ 1 / 4 →
      TimedIndist q t (r * η + 64 * r * q * (4 * ε) ^ r) (withBlockCipher (Law.pi layer) network E) (idealCipher Tw _)

/-- **Corollary 11.2.** A hash function takes `ℓ` gates. The overhead is that of a network of width one, in which a layer adds two
hashes to the block. -/
def LRW2Timed : Prop :=
  ∀ (Tw : Type) [Finite Tw] [Bits Tw] (n r q t ℓ e : ℕ) (δ η : ℝ) (H : Law (Tw → Str n)) (E : Law (Perm (Str n))),
    1 ≤ r → XorUniversal δ H → 1 / 2 ^ n ≤ δ → (r + 1) ^ 2 * q * δ ≤ 1 / 4 →
    (∀ h ∈ H.support, HasCirc h ℓ) → (∀ π ∈ E.support, HasCirc (bothWays π) e) →
    TimedIndist q (t + overhead n 1 r q (2 * (ℓ + n)) e) η (E.map bothWays) (idealPermutation _) →
    TimedIndist q t (r * η + 64 * r * q * (4 * q * δ) ^ r) (withBlockCipher (H.iid (Fin r)) cascade E) (idealCipher Tw _)

/-! ## In linear time, from security under `r` keys at once

Here the assumption is that the block cipher under `r` independent keys looks like `r` independent uniform permutations. The reduction
has them all as oracles, and only evaluates the layers. -/

/-- **The S-boxes may be a block cipher that is secure under `r` keys.** -/
def SecretSBoxesManyKeys : Prop :=
  ∀ (Tw : Type) [Finite Tw] [Bits Tw] (n w r q t ℓ : ℕ) (δ η : ℝ) (layer : Fin (r + 1) → Law (Layer Tw (Str n) w))
    (E : Law (Perm (Str n))),
    1 ≤ w → 1 ≤ r → 0 ≤ δ → (∀ i, SuperUniversal δ (layer i)) → (∀ i, ∀ T ∈ (layer i).support, HasCirc (access T) ℓ) →
    TimedIndist (2 * r * w * q) (t + 2 * q * ((r + 1) * ℓ + 3 * w * n)) η ((E.iid (Fin r)).map access) (idealCipher (Fin r) _) →
    let ε : ℝ := w * (w * q) * δ
    (r + 1) ^ 2 * w * ε ≤ 1 / 4 →
      TimedIndist q t (η + 64 * r * q * (4 * ε) ^ r) (withBlockCipher (Law.pi layer) network E) (idealCipher Tw _)

/-- **Cascaded LRW2 with a block cipher that is secure under `r` keys.** -/
def LRW2ManyKeys : Prop :=
  ∀ (Tw : Type) [Finite Tw] [Bits Tw] (n r q t ℓ : ℕ) (δ η : ℝ) (H : Law (Tw → Str n)) (E : Law (Perm (Str n))),
    1 ≤ r → XorUniversal δ H → 1 / 2 ^ n ≤ δ → (r + 1) ^ 2 * q * δ ≤ 1 / 4 → (∀ h ∈ H.support, HasCirc h ℓ) →
    TimedIndist (2 * r * q) (t + 2 * q * ((r + 1) * (2 * (ℓ + n)) + 3 * n)) η ((E.iid (Fin r)).map access) (idealCipher (Fin r) _) →
    TimedIndist q t (η + 64 * r * q * (4 * q * δ) ^ r) (withBlockCipher (H.iid (Fin r)) cascade E) (idealCipher Tw _)

end TweakableRounds.Statements
