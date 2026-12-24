import OneKey.Definitions

/-!
# The theorems

First the results of the paper's abstract and introduction, with the sum-capture theorem, and then the known results with
which it compares them. Blocks have `n` bits, the cipher has `r` rounds, and the paper's `N` is `2 ^ n`. The bounds are real
numbers.
-/

namespace OneKey
open Cryptography Equiv Finset

/-! ## The paper's results -/

/-- **Theorem 1.1 (One key suffices).** The round keys may be related in any way, as long as none of them takes any value
with probability above `δ`. -/
def OneKeySuffices : Prop :=
  ∀ (n r qe qp : ℕ) (δ : ℝ) (keys : Law (Fin (r + 1) → Block n)), 1 ≤ n → 1 ≤ r → 1 ≤ qe → 1 ≤ qp →
    (∀ i a, (keys.pr fun k => k i = a) ≤ δ) →
    Adv keys keyAlternating qe qp ≤ (256 * r * n) ^ (3 * r) * δ * qp * qe ^ (1 / r : ℝ)

/-- With the same key in every round and `r` fixed, a constant advantage takes `N ^ (r / (r + 1)) / poly(n)` queries. -/
def RepeatedKeyIsSecure : Prop :=
  ∀ n r q : ℕ, 1 ≤ n → 1 ≤ r → 1 ≤ q →
    Adv (repeatedKey n r) keyAlternating q q ≤ (256 * r * n) ^ (3 * r) * q ^ ((r + 1) / r : ℝ) / 2 ^ n

/-- **Theorem 1.2 (An explicit bound)**, for three or more rounds and any bijective key schedule. -/
def ExplicitBound : Prop :=
  ∀ (n r q : ℕ) (γ : Fin (r + 1) → Perm (Block n)), 64 ≤ n → 3 ≤ r → 1 ≤ q → q ≤ 2 ^ n →
    let N : ℝ := 2 ^ n
    Adv (bijectiveSchedule γ) keyAlternating q q ≤
      (r + 1) * Real.log (6 * N / q) * (5 * q ^ 2 / (2 * N ^ (3 / 2 : ℝ)) + 2 ^ 12 * n * q / N)

/-- With these round keys, `2 ^ bits` queries to the cipher and to each permutation give an advantage of at most `ε`. -/
def Withstands {n r : ℕ} (keys : Law (Fin (r + 1) → Block n)) (bits ε : ℝ) : Prop :=
  ∀ q : ℕ, q ≤ (2 : ℝ) ^ bits → Adv keys keyAlternating q q ≤ ε

/-- **Table 1**, the row for three rounds and one key. It holds for every bijective key schedule. -/
def RealBlockSizes : Prop :=
  (∀ γ : Fin (3 + 1) → Perm (Block 128),
    Withstands (bijectiveSchedule γ) 91.4 (1 / 2) ∧ Withstands (bijectiveSchedule γ) 69.5 (1 / 2 ^ 32)) ∧
  (∀ γ : Fin (3 + 1) → Perm (Block 256),
    Withstands (bijectiveSchedule γ) 187 (1 / 2) ∧ Withstands (bijectiveSchedule γ) 171.3 (1 / 2 ^ 32))

/-- The paper's `𝒮ᵣ`, the sets of round keys whose sum can link two queries. They are all the nonempty sets, except those of
even size that contain both the first key and the last. -/
def IsLinkSet {r : ℕ} (S : Finset (Fin (r + 1))) : Prop :=
  S.Nonempty ∧ ¬(Even S.card ∧ 0 ∈ S ∧ Fin.last r ∈ S)

/-- **Theorem 1.3 (One permutation).** The rounds can share their permutation if sums of round keys are hard to guess. -/
def OnePermutationSuffices : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, ∀ (n q : ℕ) (δ : ℝ) (keys : Law (Fin (r + 1) → Block n)), 1 ≤ n → 1 ≤ q →
    (∀ S a, IsLinkSet S → (keys.pr fun k => ∑ i ∈ S, k i = a) ≤ δ) →
    Adv keys onePermutation q q ≤ C * n ^ (3 * r) * δ * q ^ ((r + 1) / r : ℝ)

/-- One key and one permutation suffice, if the key is rotated by one bit between the rounds. -/
def RotatedKeyIsSecure : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, ∀ n q : ℕ, r < n → 1 ≤ q →
    Adv (rotatedKey n r) onePermutation q q ≤ C * n ^ (3 * r) * q ^ ((r + 1) / r : ℝ) / 2 ^ n

/-- Let `adv n q` be the advantage of `q` queries against some cipher on `n` bits. Whenever it reaches a given constant,
`poly(n) q` queries also break `r` rounds with independent keys and independent permutations. -/
def MatchesIndependentKeys (r : ℕ) (adv : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ n q : ℕ, C ≤ n → 1 ≤ q →
    ε ≤ adv n q → 1 / 2 ≤ Adv (independentKeys n r) keyAlternating (n ^ C * q) (n ^ C * q)

/-- **The abstract's summary.** With one key the attacker needs just as many queries as with independent keys, up to a factor
polynomial in `n`. The same holds with one rotated key and one permutation. (It needs no more either. The theorem
`no_more_queries` derives that from the known results below.) -/
def JustAsManyQueries : Prop :=
  (∀ r, 1 ≤ r → MatchesIndependentKeys r fun n q => Adv (repeatedKey n r) keyAlternating q q) ∧
  (∀ r, 2 ≤ r → MatchesIndependentKeys r fun n q => Adv (rotatedKey n r) onePermutation q q)

/-- **The main estimate (4.1)**, in expectation, for chains of length `r + 1`. Whatever the distinguisher asks in the ideal
world, all but about `M` keys have at most `q ^ (r + 1) / M ^ r` chains, up to the powers of `W` in Proposition 9.1. -/
def MainEstimate : Prop :=
  ∀ (n r q : ℕ) (M : ℝ) (D : QueryAlg (Query (Fin r) (Block n)) (Block n) Bool), 1 ≤ n → 1 ≤ r → 1 ≤ q →
    IsDistinguisher q q D →
    let W : ℝ := (64 * r * n) ^ 3
    W ^ r * q ≤ M →
    (idealWorld.ex fun O => #{K | W ^ (r + 1).choose 2 * q ^ (r + 1) / M ^ r < #(chainsFor D O K)}) ≤ 2 * M

/-- **Few keys can be tested** (Sections 2 to 4). Whatever the distinguisher asks in the ideal world, the expected number of
keys with a chain is small. For fixed `r`, reaching most keys takes `N ^ (r / (r + 1)) / poly(n)` queries. -/
def FewKeysHaveAChain : Prop :=
  ∀ (n r q : ℕ) (D : QueryAlg (Query (Fin r) (Block n)) (Block n) Bool), 1 ≤ n → 1 ≤ r → 1 ≤ q → IsDistinguisher q q D →
    (idealWorld.ex fun O => #{K | (chainsFor D O K).Nonempty}) ≤ (256 * r * n) ^ (3 * r) * q ^ ((r + 1) / r : ℝ)

/-- The same for the running example of Sections 2 and 3, where the polynomial factor above exceeds `N`. With `2 ^ 89`
queries of each kind against three rounds on 128 bits there can be `2 ^ 139` chains (`MoreChainsThanKeys`). On average at
most one key in 256 has a chain. -/
def FewKeysHaveAChainOn128Bits : Prop :=
  ∀ D : QueryAlg (Query (Fin 3) (Block 128)) (Block 128) Bool, IsDistinguisher (2 ^ 89) (2 ^ 89) D →
    (idealWorld.ex fun O => #{K | (chainsFor D O K).Nonempty}) ≤ 2 ^ 120

open Classical in
/-- **Theorem 8.5 (Sum capture)**, for keyed permutations in which at most `μ` keys send a given input to a given output. `D`
queries one uniform permutation. Except with small probability, for all sets `V` and `U` at once, there are few ways to get
from `V` to `U` through an entry that `D` has learned. -/
def SumCaptureTheorem : Prop :=
  ∀ (n q μ : ℕ) (K : Type) [Fintype K] (ψ ψ' : K → Perm (Block n)) (D : QueryAlg (Query Empty (Block n)) (Block n) Bool),
    4 * q ≤ 2 ^ n → IsDistinguisher q 0 D → (∀ v u, #{k | ψ k v = u} ≤ μ) → (∀ v u, #{k | ψ' k v = u} ≤ μ) →
    (idealWorld.pr fun O => ∃ V U : Finset (Block n),
      (μ * (4 * q * #U * #V / (3 * 2 ^ n) + 4 * √(n * q * #U * #V)) : ℝ) <
        #{(k, a, u, v, b) : K × Block n × Block n × Block n × Block n |
          a ∈ V ∧ Learns D O none u v ∧ b ∈ U ∧ ψ k a = u ∧ ψ' k v = b}) ≤ 2 * 2 ^ n * Real.exp (-2 * n)

/-! ## The known results

The paper quotes or sketches these. They are proved here, so that its comparisons hold in one and the same model. The last
five construct distinguishers, and so they also show that the definitions let a distinguisher do what it should. -/

/-- The bound (1.2) of Hoang and Tessaro, for independent round keys. -/
def IndependentKeysAreSecure : Prop :=
  ∀ n r qe qp : ℕ, Adv (independentKeys n r) keyAlternating qe qp ≤ qe * (4 * qp / 2 ^ n) ^ r

/-- Table 1, the row for three rounds and independent keys. -/
def RealBlockSizesForIndependentKeys : Prop :=
  (Withstands (independentKeys 128 3) 94.2 (1 / 2) ∧ Withstands (independentKeys 128 3) 86.5 (1 / 2 ^ 32)) ∧
  (Withstands (independentKeys 256 3) 190.2 (1 / 2) ∧ Withstands (independentKeys 256 3) 182.5 (1 / 2 ^ 32))

/-- The generic attack (Bogdanov et al., Gaži). Under every key schedule, with many permutations or with one, it has
advantage 1/2 once `qe * qp ^ r` is about `N ^ r`. So for uniform round keys and a constant advantage, Theorem 1.1 has the
right trade-off between the two kinds of queries, up to its polynomial factor. -/
def TradeOffIsOptimal : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℕ, ∀ (n qe qp : ℕ) (keys : Law (Fin (r + 1) → Block n)), qe ≤ 2 ^ n → qp ≤ 2 ^ n →
    C * (2 ^ n) ^ r ≤ qe * qp ^ r →
    1 / 2 ≤ Adv keys keyAlternating qe qp ∧ 1 / 2 ≤ Adv keys onePermutation qe qp

/-- With equally many queries of each kind, the generic attack takes `O(N ^ (r / (r + 1)))` of them. So the exponent in the
theorems above is the right one. -/
def ExponentIsOptimal : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, ∀ (n q : ℕ) (keys : Law (Fin (r + 1) → Block n)), C ≤ n →
    C * (2 ^ n : ℝ) ^ (r / (r + 1) : ℝ) ≤ q →
    1 / 2 ≤ Adv keys keyAlternating q q ∧ 1 / 2 ≤ Adv keys onePermutation q q

/-- Trying keys gives an advantage of order `q / N`. So against few queries, from two rounds on, one key is not as good as
many. -/
def TryingKeysWorks : Prop :=
  ∀ n r q : ℕ, 2 ≤ n → 2 ≤ q → q ≤ 2 ^ n → q / (5 * 2 ^ n) ≤ Adv (repeatedKey n r) keyAlternating q q

/-- The slide attack (Biryukov and Wagner, Chen et al.). If the rounds share both the permutation and the key, then `O(√N)`
queries give advantage 1/2, however many rounds there are. So with one permutation, it is not enough that each round key is
hard to guess. -/
def IdenticalRoundsFall : Prop :=
  ∃ C : ℝ, ∀ n r q : ℕ, C ≤ n → C * √(2 ^ n) ≤ q → 1 / 2 ≤ Adv (repeatedKey n r) onePermutation q q

/-- The example of Tessaro and Zhang. Against three rounds, `q = 2 ^ m` queries can make `q³ / N` chains on average. That is
more than there are keys once `q > N ^ (2 / 3)`, so `FewKeysHaveAChain` cannot be proved by bounding the expected number of
chains. Yet these chains test only `q` keys. -/
def MoreChainsThanKeys : Prop :=
  ∀ n m : ℕ, m ≤ n → ∃ D : QueryAlg (Query (Fin 3) (Block n)) (Block n) Bool, IsDistinguisher (2 ^ m) (2 ^ m) D ∧
    (2 ^ m) ^ 3 / 2 ^ n ≤ (idealWorld.ex fun O => ∑ K, (#(chainsFor D O K) : ℝ)) ∧
    ∀ O, #{K | (chainsFor D O K).Nonempty} ≤ 2 ^ m

end OneKey
