import CostOfPrivacy.Definitions

/-!
# What is proved

The five rows of the paper's Table 1 are `OTBound`, `TripleLeadingTerm`, `ThreePartyBits`, `TwoMessageBound` and
`ManyMessageTotal`. The last section shows that none of them holds for want of protocols. Each statement is proved,
with no assumptions, in `CostOfPrivacy.Main` or a file that it imports.
-/

namespace CostOfPrivacy

open Real (logb)

/-! ## Two parties need 2n oblivious transfers (Section 7) -/

/-- **Theorem 7.1.** A correlation with strings of `ℓ` bits and max-information somewhat below `2 n` serves
for only a `2 ^ (-Ω(2ⁿ))` fraction of the functions. -/
def TwoPartyBound : Prop :=
  ∀ (n ℓ : ℕ) (R : Type) [Finite R] (D : Correlation 2 R), Nat.card R ≤ 2 ^ ℓ →
    maxInfo D ≤ 2 * n - 2 * logb 2 (n + ℓ) - 16 →
    fraction (fun f : Fn 2 n => TwoPartyComputable D f) ≤ 2 ^ (-(2 ^ n / 32) : ℝ)

/-- **Corollary 7.2.** Almost all functions need more than `2 n - 2 log n - 21` random OTs. -/
def OTBound : Prop :=
  AlmostAll₂ fun n f => ∀ m : ℕ, TwoPartyComputable (copies m randomOT) f → 2 * n - 2 * logb 2 n - 21 < m

/-- **The bound also holds in the OT-hybrid model**, for the largest number of calls in any execution. The calls may
be adaptive and in either direction. -/
def OTCallsBound : Prop :=
  AlmostAll₂ fun n f => ∀ m : ℕ, HybridComputable m f → 2 * n - 2 * logb 2 n - 21 < m

/-! ## Many parties need k(k-1)n/2 triples (Section 8) -/

/-- **Theorem 8.1.** A correlation with strings of `ℓ` bits and max-information somewhat below
`(k choose 2) n` gives shares of at most a `2 ^ (-k² 2ⁿ)` fraction of the functions. -/
def ManyPartyBound : Prop :=
  ∀ (k n ℓ : ℕ) (R : Type) [Finite R] (D : Correlation k R), 2 ≤ k → 1 ≤ n → Nat.card R ≤ 2 ^ ℓ →
    maxInfo D < k.choose 2 * n - (k - 1) * logb 2 (16 * k ^ 2 * (n + ℓ + 1)) →
    fraction (fun f : Fn k n => SharesComputable D f) ≤ 2 ^ (-(k ^ 2 * 2 ^ n) : ℝ)

/-- **Corollary 8.3.** Shares of almost all functions need `(k choose 2) n - O(k log (k n))` triples. -/
def TripleBound : Prop :=
  ∃ C : ℝ, AlmostAll fun k n f => ∀ m : ℕ, SharesComputable (copies m (triple k)) f →
    k.choose 2 * n - C * k * logb 2 (k * n) ≤ m

/-- **So they need at least `(1/2 - o(1)) k² n` triples as `k` grows.** -/
def TripleLeadingTerm : Prop :=
  ∀ c : ℝ, c < 1 / 2 → ∃ k₀ : ℕ,
    AlmostAll fun k n f => k₀ ≤ k → ∀ m : ℕ, SharesComputable (copies m (triple k)) f → c * k ^ 2 * n ≤ m

/-! ## Three parties need 7n bits (Section 9) -/

/-- **Theorem 9.2.** Up to `O(log n)`, the transcripts of Carol's two channels have entropy at least `4 n`, those of
Alice's and those of Bob's at least `5 n`, and the entropies of the three channels add up to at least `7 n`. -/
def ThreePartyEntropy : Prop :=
  ∃ C : ℝ, AlmostAll₂ fun n f => ∀ (M : Type) (π : Protocol 3 n Unit M), π.ComputesForCarol f →
    4 * n - C * logb 2 n ≤ π.H (fun e => (π.channel e 0 2, π.channel e 1 2)) ∧
    5 * n - C * logb 2 n ≤ π.H (fun e => (π.channel e 0 1, π.channel e 0 2)) ∧
    5 * n - C * logb 2 n ≤ π.H (fun e => (π.channel e 0 1, π.channel e 1 2)) ∧
    7 * n - C * logb 2 n ≤ π.H (π.channel · 0 1) + π.H (π.channel · 0 2) + π.H (π.channel · 1 2)

/-- **Corollary 9.6(a).** On every input, three parties send at least `7 n - O(log n)` bits in expectation. -/
def ThreePartyBits : Prop :=
  ∃ C : ℝ, AlmostAll₂ fun n f => ∀ π : Protocol 3 n Unit (List Bit), π.ComputesForCarol f → π.HasPrefixFreeMessages →
    ∀ x, 7 * n - C * logb 2 n ≤ (π.plainRun x).ex fun e => π.bitsSent e

/-- **Corollary 9.6(c).** Two parties need `4 n - O(log n)` bits from the dealer to compute shares of `f`, even if
the correlation is chosen to suit `f`. The bound is on its entropy, and so on the total length of its strings. -/
def TailoredCorrelationBound : Prop :=
  ∃ C : ℝ, AlmostAll₂ fun n f => ∀ (R : Type) (D : Correlation 2 R), SharesComputable D f →
    4 * n - C * logb 2 n ≤ D.entropy

/-! ## Two simultaneous messages need 4n bits (Section 10) -/

/-- **Theorem 10.2.** With constant errors such that `γ = 1 - 2 δ - ε` is positive, the two messages have at least
`4 n - 2 log n - 9 log (1 / γ) - 35` bits. The case `δ = ε = 0` gives Corollary 9.6(b). -/
def TwoMessageBound : Prop :=
  ∀ δ ε : ℝ, 0 ≤ δ → 0 ≤ ε → 2 * δ + ε < 1 →
    AlmostAll₂ fun n f => ∀ π : PSM 2 n, π.Correct f δ → π.Private f ε →
      4 * n - 2 * logb 2 n - 9 * logb 2 (1 / (1 - 2 * δ - ε)) - 35 ≤ π.communication

/-- **The condition `2 δ + ε < 1` is necessary.** Without it, `2 n + 4` bits suffice for every function. -/
def TwoMessageThreshold : Prop :=
  ∀ δ ε : ℝ, 0 ≤ δ → 0 ≤ ε → 1 ≤ 2 * δ + ε →
    ∀ (n : ℕ) (f : Fn 2 n), ∃ π : PSM 2 n, π.Correct f δ ∧ π.Private f ε ∧ π.communication ≤ 2 * n + 4

/-! ## Many simultaneous messages need k²n/3 bits (Section 11) -/

/-- **Theorem 11.2.** With constant errors, or with weak privacy, all but `2 + 11 γ⁻¹ √(k / n)` of the parties send
more than `k n / 3 - 5 log (k n)` bits. -/
def ManyMessageBound : Prop :=
  ∀ δ ε : ℝ, 0 ≤ δ → 0 ≤ ε → 2 * δ + ε < 1 →
    AlmostAll fun k n f => ∀ π : PSM k n, (π.Correct f δ ∧ π.Private f ε) ∨ π.WeaklyPrivate f →
      Nat.card {i // π.length i ≤ k * n / 3 - 5 * logb 2 (k * n)} ≤ 2 + 11 / (1 - 2 * δ - ε) * √(k / n)

/-- **So the communication is at least `(1/3 - o(1)) k² n` as `k` grows.** -/
def ManyMessageTotal : Prop :=
  ∀ δ ε : ℝ, 0 ≤ δ → 0 ≤ ε → 2 * δ + ε < 1 → ∀ c : ℝ, c < 1 / 3 → ∃ k₀ : ℕ,
    AlmostAll fun k n f => k₀ ≤ k → ∀ π : PSM k n, (π.Correct f δ ∧ π.Private f ε) ∨ π.WeaklyPrivate f →
      c * k ^ 2 * n ≤ π.communication

/-- **Proposition 11.4.** For weakly private protocols with one-bit inputs, the constant rises from 1/3 to 3/8, and
some party sends about `k / 2` bits. -/
def OneBitInputsBound : Prop :=
  AlmostAll fun k n f => n = 1 → ∀ π : PSM k n, π.WeaklyPrivate f →
    3 * k ^ 2 / 8 - 6 * k * logb 2 k ≤ π.communication ∧ ∃ i, k / 2 - 5 * logb 2 k < π.length i

/-- Perfect protocols are weakly private, so Proposition 11.4 applies to them. -/
def PerfectIsWeaklyPrivate : Prop :=
  ∀ (k n : ℕ) (f : Fn k n) (π : PSM k n), π.Correct f 0 → π.Private f 0 → π.WeaklyPrivate f

/-! ## Short messages suffice for weak privacy (Section 12) -/

/-- **Proposition 12.1.** Every function of `k` bits has a weakly private protocol with messages of `2 k` bits. -/
def WeakPrivacyManyParties : Prop :=
  ∀ (k : ℕ) (f : Fn k 1), 0 < k → ∃ π : PSM k 1, π.WeaklyPrivate f ∧ ∀ i, π.length i = 2 * k

/-- **Remark 12.2.** Every two-party function has a weakly private protocol with messages of `n + 4` bits. -/
def WeakPrivacyTwoParties : Prop :=
  ∀ (n : ℕ) (f : Fn 2 n), ∃ π : PSM 2 n, π.WeaklyPrivate f ∧ ∀ i, π.length i = n + 4

/-! ## The models can compute what they should -/

/-- Each random OT and each triple has one bit of max-information (Example 6.7). -/
def MaxInfoCounts : Prop :=
  ∀ m : ℕ, maxInfo (copies m randomOT) = m ∧ ∀ k, 2 ≤ k → maxInfo (copies m (triple k)) = m

/-- A protocol with at most `m` calls to OT can be run on `m` random OTs (after Definition 6.8). -/
def RandomOTsImplementCalls : Prop :=
  ∀ (m n : ℕ) (f : Fn 2 n), ComputableWithOTCalls m f →
    ∃ (M : Type) (π : Protocol 2 n _ M), π.ComputesPrivately (copies m randomOT) f

/-- The inner product needs only `n` OTs (Section 2). -/
def InnerProductProtocol : Prop := ∀ n : ℕ, ComputableWithOTCalls n fun x : Inputs 2 n => ∑ i, x 0 i * x 1 i

/-- With `2ⁿ` OTs, two parties can compute every function. -/
def OTsSuffice : Prop := ∀ (n : ℕ) (f : Fn 2 n), ComputableWithOTCalls (2 ^ n) f

/-- With enough triples, `k` parties can compute shares of every function. -/
def TriplesSuffice : Prop :=
  ∀ (k n : ℕ) (f : Fn k n), 0 < k → ∃ m, SharesComputable (copies m (triple k)) f

/-- One triple for each AND gate is enough (Section 4), whatever the number of parties. -/
def OneTriplePerAnd : Prop :=
  ∀ (k n m : ℕ) (gate : Fin m → Fn k n) (f : Fn k n), 0 < k →
    (∀ t : Fin m, ∃ l r, IsXorOf gate t l ∧ IsXorOf gate t r ∧ gate t = l * r) → IsXorOf gate m f →
    SharesComputable (copies m (triple k)) f

/-- Every function has a private three-party protocol with prefix-free messages. -/
def ThreePartiesSuffice : Prop :=
  ∀ (n : ℕ) (f : Fn 2 n), ∃ π : Protocol 3 n Unit (List Bit), π.ComputesForCarol f ∧ π.HasPrefixFreeMessages

/-- Every function has a perfect PSM protocol. -/
def SimultaneousMessagesSuffice : Prop :=
  ∀ (k n : ℕ) (f : Fn k n), 0 < k → ∃ π : PSM k n, π.Correct f 0 ∧ π.Private f 0

end CostOfPrivacy
