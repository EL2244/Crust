import Shared.Probability.Basic
import Shared.Complexity.Definitions.Classes

/-!
# Towers of random hash functions

This is a variant of Definition 6.2. A tower has a random hash function at each level, and the hash of level `j` is worth about
`j` bits. From one hash function of a high level one can derive many of a lower level, and these are a fair sample of that
level.

We have a level for every number of bits, where the paper has only the levels whose numbers of bits double. Two levels have
to be nested only if the higher one has about eight times as many bits, so a tower of Definition 6.2 gives one of ours
(`Printed/Link`). We do not need its condition (Conditional universality). The conditions that involve the group, which are
invariance and (Universality) for subgroups, are stated in `Actions/InQuotients`.

This folder proves two things. In any family of towers the sample predicts the vote (`AllParameters`), and linear hashes form
a tower (`Linear`).
-/

noncomputable section
namespace OneWayActions

/-- A random hash function on `Ω`. Its key is the paper's *descriptor*. -/
structure RandomHash (Ω : Type) : Type 1 where
  (Key Value : Type)
  keys : Law Key
  hash : Key → Ω → Value

/-- For `ω'` drawn from `μ'`, the mean of any bounded function over `sample ω'` estimates its mean over `μ` with mean
squared error at most `ε`. This is all that the proof uses of the paper's condition (Maximal correlation). -/
def IsFair {K K' : Type} (μ : Law K) (μ' : Law K') (sample : K' → Law K) (ε : ℝ) : Prop :=
  ∀ f : K → ℝ, (∀ ω, |f ω| ≤ 1) → (μ'.ex fun ω' => ((sample ω').ex f - μ.ex f) ^ 2) ≤ ε

namespace RandomHash
variable {Ω : Type} (coarse fine : RandomHash Ω)

/-- Two distinct positions have the same hash with probability at most `ε`. -/
def Separates (h : RandomHash Ω) (ε : ℝ) : Prop := ∀ z z', z ≠ z' → (h.keys.pr fun ω => h.hash ω z = h.hash ω z') ≤ ε

/-- Each key votes for a hash value, or abstains. -/
abbrev Voter (h : RandomHash Ω) : Type := h.Key → Law (Option h.Value)

/-- The share of the votes that go to the hash of `z`, among keys drawn from `μ`. -/
def share (h : RandomHash Ω) (Φ : h.Voter) (μ : Law h.Key) (z : Ω) : ℝ :=
  μ.ex fun ω => (Φ ω).pr (· = some (h.hash ω z))

/-- Every hash in the sample can be computed from the fine hash. -/
def Refines (sample : fine.Key → Law coarse.Key) : Prop :=
  ∀ ω', ∀ ω ∈ (sample ω').support, ∀ z z', fine.hash ω' z = fine.hash ω' z' → coarse.hash ω z = coarse.hash ω z'

/-- Except with probability `ε`, every fine class that has a share `θ` in the sample contains a position that has a share
`θ'` in the whole vote. Such positions are few, so this is the paper's condition (Short list). -/
def NoFalseWinner (sample : fine.Key → Law coarse.Key) (θ θ' ε : ℝ) : Prop :=
  ∀ Φ : coarse.Voter, (fine.keys.pr fun ω' => ¬∀ u, θ ≤ coarse.share Φ (sample ω') u →
    ∃ z, fine.hash ω' z = fine.hash ω' u ∧ θ' ≤ coarse.share Φ coarse.keys z) ≤ ε

/-- What a tower asks of a `coarse` hash of level `j` and a `fine` one that is at least `3 g` levels higher. Each fine key
gives a sample of coarse keys. The sample is fair, and it has no false winner, down to shares of about `2 ^ (-j / 2)`. -/
def Nested (j g loss : ℕ) : Prop :=
  ∃ sample, coarse.Refines fine sample ∧ IsFair coarse.keys fine.keys sample (loss / 2 ^ (3 * g)) ∧
    ∀ θ : ℝ, 0 < θ → 10 ^ 4 ≤ θ ^ 2 * 2 ^ j → coarse.NoFalseWinner fine sample θ (θ / 2) (loss / (θ ^ 4 * 2 ^ g))

end RandomHash

/-- **A tower** (a variant of Definition 6.2, with a level for every number of bits). Collisions are rare, and the further apart
two levels are, the better the sample. -/
structure Tower (Ω : Type) : Type 1 where
  level : ℕ → RandomHash Ω
  height : ℕ
  /-- A factor that the estimates may lose. It will be polynomial in the parameter. -/
  loss : ℕ
  separates : ∀ j ≤ height, (level j).Separates (1 / 2 ^ j)
  nested : ∀ j j' g, j + 3 * g ≤ j' → 8 * (j + 1) ≤ j' → j' ≤ height → (level j).Nested (level j') j g loss

/-- A tower for every parameter `n`, on positions that can be written with polynomially many bits. -/
structure Towers (Ω : ℕ → Type) [∀ n, Finite (Ω n)] : Type 1 where
  tower : ∀ n, Tower (Ω n)
  degree : ℕ
  card_le : ∀ n, Nat.card (Ω n) ≤ 2 ^ Complexity.poly degree n
  loss_le : ∀ n, (tower n).loss ≤ Complexity.poly degree n

/-- The length of the encodings for the parameter `n`. -/
def Towers.length {Ω : ℕ → Type} [∀ n, Finite (Ω n)] (T : Towers Ω) (n : ℕ) : ℕ :=
  5 * (Complexity.poly T.degree n + n + 2)

end OneWayActions
