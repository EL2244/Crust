import EKEM.Definitions.Programs

/-! # Key encapsulation in the quantum random-oracle model (Definition 11.1) -/

noncomputable section
namespace EKEM

/-- A key encapsulation mechanism that uses a hash function. Public keys, ciphertexts and shared keys are bit strings.
The result `none` is an abort or a rejection. -/
structure HashedKEM : Type 1 where
  Secret : Type
  /-- A public key and a secret key. -/
  keyGen : Hash → Law (Option (List Bool × Secret))
  /-- From a public key, a ciphertext and a shared key. -/
  encaps : Hash → List Bool → Law (Option (List Bool × List Bool))
  decaps : Hash → Secret → List Bool → Option (List Bool)

/-- The longest input or output of a query, in bits. This is 2²⁷ bytes. -/
irreducible_def maxQuery : ℕ := 2 ^ 30

/-- The greatest number of challenges, over all keys. -/
irreducible_def maxChallenges : ℕ := 2 ^ 32

/-- The two queries of the chosen-ciphertext game. -/
inductive Query
  | challenge
  | decapsulate

namespace HashedKEM
variable (E : HashedKEM)

/-- The probability that nothing aborts and the receiver obtains the sender's key. -/
def success : ℝ :=
  (randomOracle maxQuery).ex fun H => (E.keyGen H).ex fun
    | none => 0
    | some (pk, sk) => (E.encaps H pk).pr fun r => ∃ ct key, r = some (ct, key) ∧ E.decaps H sk ct = some key

/-- The chosen-ciphertext game with the hidden bit `b`. A question begins with the index of a key, in 32 bits. The state
lists the challenges so far. Shared keys have 512 bits. -/
def game (H : Hash) (keys : List (List Bool × E.Secret)) (b : Bool) : Game Query (List (ℕ × List Bool)) :=
  fun kind question challenges =>
    let i := number (question.take 32)
    match keys[i]?, kind with
    | none, _ => .pure none
    | some (pk, _), .challenge =>
      if challenges.length < maxChallenges then
        (E.encaps H pk).bind fun r => (randomString 512).map fun random =>
          r.map fun (ct, key) => (ct ++ if b then key else random, (i, ct) :: challenges)
      else .pure none
    | some (_, sk), .decapsulate =>
      let ct := question.drop 32
      .pure (some (flagged (if (i, ct) ∈ challenges then none else E.decaps H sk ct), challenges))

/-- The probability that the attacker, given `U` public keys, outputs 1. If anything aborts, the output counts as 0. -/
def acceptance (A : Program Query) (U : ℕ) (b : Bool) : ℝ :=
  (randomOracle maxQuery).ex fun H => ((E.keyGen H).iid (Fin U)).ex fun results =>
    match (List.ofFn results).mapM id with
    | none => 0
    | some keys => A.probIn H (E.game H keys b) [] (keys.flatMap (·.1)) (· 0 = true)

/-- The IND-CCA advantage against `U` keys. -/
def advantage (A : Program Query) (U : ℕ) : ℝ := |E.acceptance A U true - E.acceptance A U false|

end HashedKEM

/-- An attacker's steps. A query of any kind counts as 2¹⁰, as a line of the program and each time it is made. -/
def attackerSteps : Operation → ℕ
  | .elementary => 1
  | .query .. => 2 ^ 10

/-- The two classes of algorithm. -/
inductive Computer
  | classical
  | quantum

/-- A quantum computer runs every program. -/
def Computer.Runs {Query : Type} (c : Computer) (A : Program Query) : Prop := c = .classical → A.IsClassical

/-- With up to 2³² keys, every attacker of `T` steps has advantage at most `T / 2 ^ bits`. -/
def HashedKEM.Secure (E : HashedKEM) (c : Computer) (bits : ℕ) : Prop :=
  ∀ (A : Program Query) (U T : ℕ), c.Runs A → A.QueriesFit maxQuery → U ≤ 2 ^ 32 → A.CostsAtMost attackerSteps T →
    E.advantage A U ≤ T / 2 ^ bits

end EKEM
