import FeistelBeyondBirthday.Definitions

/-! # The results of "Feistel networks resist quantum queries far beyond the birthday bound"

Words have `b` bits, and `∀ᶠ b in atTop` means "for all large `b`". A contracting network has `k = n + 1` words. -/

noncomputable section
namespace FeistelBeyondBirthday
open Filter

/-! ## Balanced networks -/

/-- **The main result** (Theorem 7.1(a)). A network with `10⁶ / ε` rounds resists `B ^ (1 - ε)` quantum queries. -/
def BalancedSecurity : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, 10 ^ 6 / ε ≤ r →
    let B : ℝ := 2 ^ b
    Resists (balanced b r) (B ^ (1 - ε)) (1 / B)

/-- Theorem 7.1(b). Apart from a few bad keys, the same network is dominated by an exactly `B ^ (1 - ε)`-wise independent
permutation. -/
def BalancedIndependence : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, 10 ^ 6 / ε ≤ r →
    let B : ℝ := 2 ^ b
    NearlyIndependent (unif (Fin r → Word b → Word b)) (network feistelRound) ⌊B ^ (1 - ε)⌋₊ (1 / B) (1 / B)

/-- Section 4. For the whole codebook to be statistically close to that of an exactly `B ^ (1 - ε)`-wise independent cipher,
`10⁶ / ε` rounds are enough and `1 / ε` rounds are not. -/
def RoundsForIndependence : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ b : ℕ in atTop, ∀ r : ℕ,
    let B : ℝ := 2 ^ b
    (10 ^ 6 / ε ≤ r → ∃ ν, WiseIndependent ⌊B ^ (1 - ε)⌋₊ ν ∧ statDist (balanced b r) ν ≤ 1 / B) ∧
    (r ≤ 1 / ε → ∀ ν, WiseIndependent ⌊B ^ (1 - ε)⌋₊ ν → 1 - 1 / B ≤ statDist (balanced b r) ν)

/-- Proposition 11.5, the simpler proof. It gives both parts of Theorem 7.1 for `16000 / ε²` rounds, and security for half as many. -/
def SecurityByPeeling : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ b : ℕ in atTop, ∀ r : ℕ,
    let B : ℝ := 2 ^ b
    let D := ⌊B ^ (1 - ε)⌋₊
    (8000 / ε ^ 2 ≤ r → Resists (balanced b r) (D / 2) (1 / B)) ∧
    (16000 / ε ^ 2 ≤ r → NearlyIndependent (unif (Fin r → Word b → Word b)) (network feistelRound) D (1 / B) (1 / B))

/-- **Almost every key is good** (Lemma 11.4), for all sets of up to `B ^ (1 - ε)` plaintexts at the same time. -/
def MostKeysAreGood : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, 10 * ⌈48 / ε⌉₊ + 2 ≤ r →
    let B : ℝ := 2 ^ b
    1 - 1 / B ≤ (unif (Fin r → Word b → Word b)).pr (IsGoodKey (B ^ (1 - ε)))

/-- The exponent cannot exceed 1 (Section 1): `rB` queries and a search for the key break the network. -/
def KeySearchSucceeds : Prop :=
  ∀ b r : ℕ,
    let B : ℕ := 2 ^ b
    2 * r ≤ B → ∃ A : Attacker (Word b × Word b), A.queries ≤ r * B ∧ 1 - (2 / B : ℝ) ^ (r * B) ≤ advantage A (balanced b r)

/-! ## Contracting networks -/

/-- The number of rounds in Theorem 7.2, for `k` words: `m` subnetworks with `p` windows each. -/
def contractingRounds (k : ℕ) (g c : ℝ) : ℕ :=
  let p := 2 + ⌈(4 + c) / (g - 2)⌉₊
  let m := ⌈(k + 1 + g + c) * (k - 1 + 2 * g) / g ^ 2⌉₊
  m * (2 * (k - 1) * p + k)

/-- Theorem 7.2. The tables have `q ^ n` entries. They are independent of each other, and each need only be `D`-wise independent,
where `D = q ^ (n - g)`. Then the network resists `D / 2` queries, and with twice the rounds it is nearly `D`-wise independent. -/
def ContractingSecurity : Prop :=
  ∀ (n : ℕ) (g c : ℝ), 2 < g → g < n → 0 < c → ∃ C : ℝ, ∀ᶠ b : ℕ in atTop,
    let q : ℝ := 2 ^ b
    let D := ⌊q ^ (n - g)⌋₊
    ∀ (r : ℕ) (tables : Fin r → Law ((Fin n → Word b) → Word b)), (∀ h, (tables h).KWiseUniform D) →
      (contractingRounds (n + 1) g c ≤ r →
        Resists ((Law.pi tables).map (network contractingRound)) (D / 2) (C * q ^ (-c))) ∧
      (2 * contractingRounds (n + 1) g c ≤ r →
        NearlyIndependent (Law.pi tables) (network contractingRound) D (C * q ^ (-c)) (C * q ^ (-2 * c)))

/-- **Almost the whole codebook** (Section 5). A contracting network on `N` plaintexts, with `O(1 / ε)` words and `O(1 / ε³)` rounds,
resists `N ^ (1 - ε)` quantum queries. -/
def AlmostTheWholeCodebook : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n : ℕ, n ≤ 6 / ε ∧ ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, 1000 / ε ^ 3 ≤ r →
    let q : ℝ := 2 ^ b
    let N := q ^ (n + 1)
    Resists (contracting b n r) (N ^ (1 - ε)) (1 / q)

/-- Table 1: three contracting networks, with 9, 11 and 22 words of 48, 80 and 230 bits. -/
def ThreeNetworks : Prop :=
  Resists (contracting (b := 48) (n := 8) (r := 1022)) (2 ^ 167) (1 / 2 ^ 300) ∧
  Resists (contracting (b := 80) (n := 10) (r := 1547)) (2 ^ 439) (1 / 2 ^ 300) ∧
  Resists (contracting (b := 230) (n := 21) (r := 8170)) (2 ^ 3794) (1 / 2 ^ 300)

/-! ## The limit of the method -/

/-- Proposition 7.3. A network with `r` rounds is far from every exactly `D`-wise independent permutation once `D` is about
`B / q ^ (1 / (r - 1))`. -/
def LimitOnIndependence : Prop :=
  ∀ b n r D : ℕ, 1 ≤ n → 2 ≤ r →
    let q : ℝ := 2 ^ b
    let B := q ^ n
    let N := q ^ (n + 1)
    4 * r * B * (4 * r / q) ^ (1 / (r - 1) : ℝ) ≤ D → D ≤ N / 2 →
      ∀ ν, WiseIndependent D ν → 1 - 4 / N ≤ statDist (contracting b n r) ν

end FeistelBeyondBirthday
