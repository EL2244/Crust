import LongSecrets.Definitions
/-!
# What is proved

Nothing is assumed. The part of Korshunov's theorem that the paper uses is among the statements that are proved.
-/
namespace LongSecrets
open Finset Filter

/-! ## Almost every access structure is cheap for long secrets -/

/-- **Theorem 1.1.** Almost every access structure has schemes with information ratio `O(n⁵)` for all secrets of at least
`(4n)ⁿ` bits. They are multilinear over `F₂`. -/
def Headline : Prop :=
  ∃ C : ℝ, AlmostAll fun n Γ => ∀ ℓ ≥ (4 * n) ^ n, HasScheme (ZMod 2) Γ ℓ (C * n ^ 5)

/-- **Theorem 8.2(a).** Over every finite field, the ratio is `O(n⁵)`, and `O(n⁴)` for even `n`, with secret length at most
`(4n)ⁿ`. -/
def LongSecret : Prop :=
  ∃ C : ℝ, AlmostAll fun n Γ => ∃ L ≤ (4 * n) ^ n,
    ∀ (F : Type) [Field F] [Finite F], HasScheme F Γ L (C * n ^ (if Even n then 4 else 5))

/-- **Theorem 8.2(b).** The ratio is `n ^ O(1/η)` with secret length at most `2 ^ ((1 + η) n)`. -/
def ShorterSecret : Prop :=
  ∃ C : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → AlmostAll fun n Γ => ∃ L : ℕ, L ≤ (2 : ℝ) ^ ((1 + η) * n) ∧
    ∀ (F : Type) [Field F] [Finite F], HasScheme F Γ L ((n : ℝ) ^ (C / η))

/-- **Theorem 8.2(c).** The ratio is `O(n⁴)`, and `O(n³)` for even `n`, with secret length `2 ^ (2ⁿ - 1)`. -/
def LongerSecret : Prop :=
  ∃ C : ℝ, AlmostAll fun n Γ =>
    ∀ (F : Type) [Field F] [Finite F], HasScheme F Γ (2 ^ (2 ^ n - 1)) (C * n ^ (if Even n then 3 else 4))

/-- **Section 3.** Every access structure whose sizes in doubt lie in a range of constant width has polynomial ratio. For an
`(a:b)`-multislice the ratio is at most `8 n ^ (b - a + 2)`, with secret length at most `(4n)ⁿ`. -/
def NarrowMultislices : Prop :=
  ∀ n ≥ 3, ∃ L ≤ (4 * n) ^ n, ∀ (F : Type) [Field F] [Finite F] (Γ : AccessStructure n) (a b : ℕ),
    Γ.IsMultislice a b → HasScheme F Γ L (8 * n ^ (b - a + 2))

/-- **Section 5.** A multilinear scheme for one secret length serves for its multiples at the same ratio, and for all greater lengths
at no more than twice the ratio. -/
def Repetition : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (n L : ℕ) (c : ℝ) (Γ : AccessStructure n),
    HasScheme F Γ L c → (∀ t ≥ 1, HasScheme F Γ (t * L) c) ∧ ∀ ℓ ≥ L, HasScheme F Γ ℓ (2 * c)

/-- **Section 5.** The same holds for multilinear CDS protocols. -/
def RepetitionOfProtocols : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (ι : Type) [Finite ι] (X : ι → Type) (f : (∀ i, X i) → Bool) (L : ℕ) (c : ℝ),
    HasProtocol F f L c → (∀ t ≥ 1, HasProtocol F f (t * L) c) ∧ ∀ ℓ ≥ L, HasProtocol F f ℓ (2 * c)

/-! ## Only four sizes are in doubt -/

/-- **Theorem 8.1 (Korshunov).** Almost all access structures are `(a:b)`-multislices, where `a = ⌊n/2⌋ - 1`, and `b = a + 2` for
even `n` and `b = a + 3` for odd `n`. -/
def Korshunov : Prop :=
  AlmostAll fun n Γ => let a := n / 2 - 1; Γ.IsMultislice a (if Even n then a + 2 else a + 3)

/-! ## From CDS protocols to multislices -/

/-- **Section 2.3, the main step.** If, for each party in a set `P`, the other parties in `P` have a scheme with margin `v`, then `P`
has a scheme with margin `v + 1`, whose shares are at most `|P| - 1` times as long. The old schemes may be of any form. The three
side conditions let the dealer split the secret with Shamir's scheme, with threshold `|P| - j`. -/
def MarginStepForAnyScheme : Prop :=
  ∀ (S : Type) (n : ℕ) (c : ℝ) (Γ : AccessStructure n) (P : Finset (Fin n)) (j v : ℕ),
    IsPrimePow (Nat.card S) → n < Nat.card S → j < #P →
    (∀ i ∈ P, ∃ σ : Scheme n S, σ.HasMargin Γ (P.erase i) j v ∧ σ.ratio ≤ c) →
    ∃ σ : Scheme n S, σ.HasMargin Γ P j (v + 1) ∧ σ.ratio ≤ (#P - 1) * c

/-- **The step for multilinear schemes,** as the proof of Lemma 6.2 uses it. If the old schemes are multilinear, so is the new one.
The factor is rounded up to `n`. -/
def MarginStep : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (n L : ℕ) (c : ℝ) (Γ : AccessStructure n) (P : Finset (Fin n)) (j v : ℕ),
    n < Nat.card F ^ L → j < #P →
    (∀ i ∈ P, HasMarginScheme F Γ (P.erase i) j v L c) → HasMarginScheme F Γ P j (v + 1) L (n * c)

/-- **Lemma 6.2.** A CDS protocol for `f_Γ` gives a scheme for the sets of size `j` within `P` that has margin `v`. Each unit of
margin costs a factor `n`. -/
def SchemeWithMargin : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (n c L : ℕ) (Γ : AccessStructure n),
    2 ≤ n → 1 ≤ c → n < Nat.card F ^ L → HasProtocol F Γ.predicate L c →
    ∀ (P : Finset (Fin n)) (j v : ℕ), 1 ≤ j → j + v ≤ #P → HasMarginScheme F Γ P j v L (n ^ v * (n * c + 1))

/-- **Theorem 6.1.** A CDS protocol with ratio `c` for an `(a:b)`-multislice gives a scheme with the same secret length and with
ratio at most `2 n ^ (b - a) (n c + 1) + 1`. -/
def MultisliceFromProtocol : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (n c L : ℕ) (Γ : AccessStructure n),
    2 ≤ n → 1 ≤ c → n < Nat.card F ^ L → HasProtocol F Γ.predicate L c →
    ∀ a b, Γ.IsMultislice a b → HasScheme F Γ L (2 * n ^ (b - a) * (n * c + 1) + 1)

/-- **Section 3, Theorem 6.1 without linearity.** The protocol may be of any form, if the number of secrets is a prime power greater
than `n`. -/
def MultisliceFromAnyProtocol : Prop :=
  ∀ (S : Type) (n c : ℕ) (Γ : AccessStructure n) (π : Protocol (fun _ : Fin n => Bool) S),
    2 ≤ n → 1 ≤ c → IsPrimePow (Nat.card S) → n < Nat.card S → π.IsFor Γ.predicate → π.ratio ≤ c →
    ∀ a b, Γ.IsMultislice a b → ∃ σ : Scheme n S, σ.Realizes Γ ∧ σ.ratio ≤ 2 * n ^ (b - a) * (n * c + 1) + 1

/-- **Section 3, a secret of one bit.** A protocol of any form for one bit, with messages of `c` bits, gives a scheme for one bit whose
shares are longer than that bound by a factor `⌈log (n + 1)⌉`. -/
def MultisliceFromOneBitProtocol : Prop :=
  ∀ (n c : ℕ) (Γ : AccessStructure n) (π : Protocol (fun _ : Fin n => Bool) Bool),
    2 ≤ n → 1 ≤ c → π.IsFor Γ.predicate → π.ratio ≤ c → ∀ a b, Γ.IsMultislice a b →
    ∃ σ : Scheme n Bool, σ.Realizes Γ ∧ σ.ratio ≤ (2 * n ^ (b - a) * (n * c + 1) + 1) * Nat.clog 2 (n + 1)

/-! ## CDS protocols for long secrets -/

/-- **Theorem 7.1(a).** Every function has a protocol with ratio `2n` and secret length at most `(4n)ⁿ`. -/
def ProtocolsForLongSecret : Prop :=
  ∀ n ≥ 2, ∃ L, 2 ^ n ≤ L ∧ L ≤ (4 * n) ^ n ∧ AllHaveProtocols n L (2 * n)

/-- **Theorem 7.1(b).** For large `n`, every function has a protocol with ratio `4n (2n) ^ (2/η)` and secret length at most
`2 ^ ((1 + η) n)`. -/
def ProtocolsForShorterSecret : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, 2 ^ n ≤ L ∧ L ≤ (2 : ℝ) ^ ((1 + η) * n) ∧
    AllHaveProtocols n L (4 * n * (2 * n : ℝ) ^ (2 / η))

/-- **Section 4.2 (the parameters of Applebaum and Arkis).** Every function of `n` bits, one for each server, has a protocol with
ratio `4` and secret length `2 ^ (2ⁿ - 1)`. -/
def ProtocolsForLongerSecret : Prop :=
  ∀ n ≥ 1, ∀ (F : Type) [Field F] [Finite F] (f : (Fin n → Bool) → Bool), HasProtocol F f (2 ^ (2 ^ n - 1)) 4

/-! ## Multilinear schemes need an exponentially long secret -/

/-- **Section 3.** For almost every access structure, every multilinear scheme, over any finite field and with any secret length,
has a share of `2 ^ (n/2 - o(n))` bits. -/
def SharesMustBeLong : Prop :=
  ∀ ε : ℝ, 0 < ε → AlmostAll fun n Γ => ∀ (F : Type) [Field F] [Finite F] (L : ℕ) (σ : Scheme n (Fin L → F)),
    σ.IsMultilinear → σ.Realizes Γ → ∃ i, (2 : ℝ) ^ ((1 / 2 - ε) * n) ≤ bits (σ.Share i)

/-- **Section 3.** For almost every access structure, a multilinear scheme with polynomial ratio has a secret of
`2 ^ (n/2 - o(n))` bits. -/
def SecretMustBeLong : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, AlmostAll fun n Γ => ∀ (F : Type) [Field F] [Finite F] (L : ℕ),
    HasScheme F Γ L (n ^ d) → (2 : ℝ) ^ ((1 / 2 - ε) * n) ≤ bits (Fin L → F)

end LongSecrets
