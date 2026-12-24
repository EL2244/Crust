import Shared.Cryptography.Definitions.Queries

/-!
# Key encapsulation from a random oracle

Definitions 3.1 and 3.2 of the paper. They rest on two notions of the shared library. A `Law α` is a probability
distribution with finite support. A `QueryAlg Q R α` is a decision tree: a deterministic algorithm that queries an oracle
`Q → R` adaptively, and computes for free between its queries.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography

/-- Strings of `n` bits. -/
abbrev BitString (n : ℕ) : Type := Fin n → ZMod 2

/-- **Definition 3.1.** A key encapsulation mechanism built from a random oracle, with public keys `PK`, ciphertexts `CT`
and shared keys `Key`. Alice is the recipient and Bob is the sender. The output `none` is the paper's `⊥`. -/
structure KEM (PK CT Key : Type) where
  /-- The domain of the oracle. -/
  Point : Type
  /-- The range of the oracle. -/
  Value : Type
  AliceCoins : Type
  BobCoins : Type
  /-- Whatever Alice remembers. It may include coins for `dec`. -/
  SecretKey : Type
  [finitePoint : Finite Point]
  [finiteValue : Finite Value]
  [nonemptyValue : Nonempty Value]
  [finiteAliceCoins : Finite AliceCoins]
  [nonemptyAliceCoins : Nonempty AliceCoins]
  [finiteBobCoins : Finite BobCoins]
  [nonemptyBobCoins : Nonempty BobCoins]
  gen : AliceCoins → QueryAlg Point Value (PK × SecretKey)
  enc : PK → BobCoins → QueryAlg Point Value (CT × Option Key)
  dec : SecretKey → CT → QueryAlg Point Value (Option Key)

/-- Two outputs agree if they are the same key, and not `⊥`. -/
def Agree {Key : Type} (k k' : Option Key) : Prop := k ≠ none ∧ k = k'

namespace KEM

attribute [instance] finitePoint finiteValue nonemptyValue finiteAliceCoins nonemptyAliceCoins finiteBobCoins
  nonemptyBobCoins

variable {PK CT Key : Type} (E : KEM PK CT Key)

/-! ## The honest parties -/

abbrev Oracle : Type := E.Point → E.Value

/-- What comes of one honest execution. -/
structure Session where
  oracle : E.Oracle
  pk : PK
  ct : CT
  /-- Bob's output. -/
  sharedKey : Option Key
  /-- Alice's output. -/
  decapsulation : Option Key

/-- The honest execution, with a uniformly random oracle and independent uniform coins. -/
def session : Law E.Session := do
  let O ← randomOracle E.Point E.Value
  let r ← unif E.AliceCoins
  let ω ← unif E.BobCoins
  let (pk, sk) := (E.gen r).run O
  let (ct, key) := (E.enc pk ω).run O
  return { oracle := O, pk, ct, sharedKey := key, decapsulation := (E.dec sk ct).run O }

/-- The probability `γ` that the parties agree. -/
def agreement : ℝ := E.session.pr fun s => Agree s.sharedKey s.decapsulation

/-- The probability `δ` that they do not. -/
def failure : ℝ := 1 - E.agreement

/-- Alice's queries in making her key and then decapsulating `ct`. -/
def aliceQueries (O : E.Oracle) (r : E.AliceCoins) (ct : CT) : List E.Point :=
  (E.gen r).asked O ++ (E.dec ((E.gen r).run O).2 ct).asked O

/-- A `W`-query KEM: each party makes at most `W` queries, for every input and every oracle. -/
structure QueriesAtMost (W : ℕ) : Prop where
  alice : ∀ O r ct, (E.aliceQueries O r ct).length ≤ W
  bob : ∀ O pk ω, ((E.enc pk ω).asked O).length ≤ W

/-- Key generation alone makes at most `a` queries. -/
def GenQueriesAtMost (a : ℕ) : Prop := ∀ O r, ((E.gen r).asked O).length ≤ a

/-- Alice is non-adaptive: all her queries lie in a set of at most `W` points that depends only on her coins. -/
def NonAdaptiveAlice (W : ℕ) : Prop :=
  ∀ r, ∃ S : Finset E.Point, S.card ≤ W ∧ ∀ O ct, ∀ x ∈ E.aliceQueries O r ct, x ∈ S

/-! ## Security

Attackers are deterministic. Coins would not help them: see `MerkleKeySize.Sanity`. -/

/-- An attacker sees both messages, queries the oracle, and guesses the shared key. -/
abbrev Attacker : Type := PK → CT → QueryAlg E.Point E.Value Key

/-- The probability that the attacker outputs the shared key. -/
def success (Eve : E.Attacker) : ℝ := E.session.pr fun s => s.sharedKey = some ((Eve s.pk s.ct).run s.oracle)

/-- Some attacker with at most `T` queries finds the shared key with probability at least `p`. -/
def Breakable (T : ℕ) (p : ℝ) : Prop := ∃ Eve : E.Attacker, (∀ pk ct, (Eve pk ct).AtMost T) ∧ p ≤ E.success Eve

/-- **Definition 3.2.** The KEM has `bits` bits of security (the paper's `λ`). For keys of `κ` bits, the last term is
`1 / 2 ^ κ`. Budgets start at `T = 1`, so the key may be slightly biased. -/
def HasSecurity [Fintype Key] (bits : ℝ) : Prop :=
  ∀ (T : ℕ) (Eve : E.Attacker), 1 ≤ T → (∀ pk ct, (Eve pk ct).AtMost T) →
    E.success Eve ≤ T / 2 ^ bits + 1 / Fintype.card Key

/-- A distinguisher is also given a challenge. -/
abbrev Distinguisher : Type := PK → CT → Option Key → QueryAlg E.Point E.Value Bool

/-- The advantage in telling the shared key from a uniform key. -/
def advantage [Finite Key] [Nonempty Key] (D : E.Distinguisher) : ℝ :=
  |(E.session.pr fun s => (D s.pk s.ct s.sharedKey).run s.oracle = true) -
    (unif Key).ex fun k => E.session.pr fun s => (D s.pk s.ct (some k)).run s.oracle = true|

/-- Every distinguisher with at most `q` queries has advantage at most `ε`. -/
def Withstands [Finite Key] [Nonempty Key] (q ε : ℝ) : Prop :=
  ∀ (T : ℕ) (D : E.Distinguisher), T ≤ q → (∀ pk ct k, (D pk ct k).AtMost T) → E.advantage D ≤ ε

end KEM
end MerkleKeySize
