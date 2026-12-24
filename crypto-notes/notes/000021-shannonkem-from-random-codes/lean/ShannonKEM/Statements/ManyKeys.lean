import ShannonKEM.Definitions.ManyKeys
import ShannonKEM.Statements.Classical
/-!
# The classical theorem for many keys, and with corruptions

The paper's Theorems 14.1 and 18.1 and Corollary 18.2, with the hash function as a random oracle. Keys
grow from master seeds, as in Lemmas 18.17 and 18.18, but KeyGen has no consistency test, and an error
ends the game. The sharper guessing term at the end of Theorem 18.1 is used only in the proof of the last
row of the corollary.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Finset Params

/-- The probability that an exchange fails, for the worst matrix, slot strings, salt and message. The
paper bounds it by δ(key). -/
def Params.Implementation.keyFailure {P : Params} (X : P.Implementation) (sk : P.SecretKey) : ℝ :=
  ⨆ (H₀ : P.Hash) (x : P.Point),
    ((unif P.Hash).cond fun H => row H sk.seed = row H₀ sk.seed).pr fun H => ¬ X.Agrees H sk x

/-- A parameter set, with the constants of the paper's Table 12, Lemma 15.2 and Section 14.1. -/
structure ManyKeyLevel extends ClassicalLevel where
  /-- The losses for a public key and for a ciphertext. -/
  (ΦA ΦB : ℕ)
  /-- The solver's work for each ciphertext and for each key. -/
  (GS GU : ℕ)
  /-- The theorems cover assumed costs up to this one. -/
  Wmax : ℕ
  /-- An encryption takes about 2^30 c₁ gates and 2^16 c₂ hash queries. At level 5 the paper has
  c₁ = 62, where we have 63. -/
  (c₁ c₂ : ℕ)
  /-- The failure bounds in bits: for one key, for the worst of 2^32 keys, and for every key. -/
  (f₁ f₃₂ fAll : ℕ)

def manyKeyLevel1 : ManyKeyLevel :=
  { classicalLevel1 with
    ΦA := 3185000, ΦB := 2761000, GS := 2 ^ 31, GU := 2 ^ 34, Wmax := 2 ^ 240, c₁ := 10, c₂ := 18
    f₁ := 134, f₃₂ := 132, fAll := 128 }

def manyKeyLevel3 : ManyKeyLevel :=
  { classicalLevel3 with
    ΦA := 7260000, ΦB := 6054000, GS := 2 ^ 32, GU := 2 ^ 36, Wmax := 2 ^ 304, c₁ := 26, c₂ := 52
    f₁ := 198, f₃₂ := 197, fAll := 192 }

def manyKeyLevel5 : ManyKeyLevel :=
  { classicalLevel5 with
    ΦA := 11560000, ΦB := 10510000, GS := 2 ^ 34, GU := 2 ^ 37, Wmax := 2 ^ 370, c₁ := 63, c₂ := 133
    f₁ := 264, f₃₂ := 262, fAll := 256 }

namespace ManyKeyLevel
variable (L : ManyKeyLevel)

/-! ## Decryption failures -/

/-- The failure bound for `U` keys. -/
def δ (U : ℕ) : ℝ := 1 / 2 ^ if U ≤ 1 then L.f₁ else if U ≤ 2 ^ 32 then L.f₃₂ else L.fAll

/-- The greatest failure probability among `U` keys has mean at most `δ U`. -/
def WorstKeyRarelyFails : Prop :=
  ∀ (X : L.params.Implementation) (U : ℕ),
    withKeys (fun _ _ sk => ⨆ u : Fin U, X.keyFailure (sk u)) ≤ L.δ U

/-! ## The bounds -/

/-- The advantage for each unit of cost, against `N` ciphertexts for `V` of the `U` keys, if decoding
costs more than `WA` and `WB`. The square is the paper's Γ. -/
def perStep (WA WB : ℝ) (U V N h : ℕ) : ℝ :=
  -- decoding a syndrome of a key, decoding one of a ciphertext, guessing a message
  (√(V * L.ΦA / WA) + √(N * L.ΦB / WB) +
    √(1.02 * (V + 2 * √N + 2) / (2 ^ L.params.m * L.params.κ * h))) ^ 2 +
  -- finding a ciphertext that fails to decrypt, guessing a key seed
  1.004 * L.δ U / (L.params.κ * h) + V / 2 ^ 316

/-- Master seeds may collide or be guessed, and KeyGen may fail. -/
def seedTerm (U T h : ℕ) : ℝ := U * (U + 2 * T / h + 2) / 2 ^ 384

/-- The price of a decapsulation query: an encryption, the digest, two gates for each bit of a
ciphertext, and three more hash queries. -/
def price (h : ℕ) : ℕ :=
  (2 ^ 30 * L.c₁ + 2 ^ 20 + 2 ^ 16 * L.c₂ * h + 1) + L.params.digestGates +
    2 * Fintype.card L.params.CiphertextPosition + 3 * h

/-- The paper's T': the attacker's cost `T`, with the overheads. The two 2s are ours, and pay for wires
that hold the constant 0. -/
def totalCost (U S T h : ℕ) : ℕ :=
  T + 2 + L.G + S * (L.GS + L.params.digestGates + 2 + h) + U * L.GU

/-- Every attacker on `U` keys and `S` ciphertexts has advantage at most `bound T h`, where `T` is her
cost. She pays `h ≥ 2^14` for a hash query, and at least `price h` for a decapsulation. -/
def AdvantageAtMost (U S : ℕ) (bound : (T h : ℕ) → ℝ) : Prop :=
  ∀ (X : L.params.Implementation) (recipient : Fin S → Fin U) (h d : ℕ), 2 ^ 14 ≤ h → L.price h ≤ d →
    ∀ E : L.params.ManyKeyAttacker U S h d,
      X.manyKeyAdvantage recipient (World.Accepts E) ≤ bound E.cost h

/-- **The general bound**, for any assumed costs. -/
def GeneralBound : Prop :=
  ∀ WA ∈ Ioc 0 L.Wmax, ∀ WB ∈ Ioc 0 L.Wmax, L.problem.IsHard (WA : ℕ) → L.problem.IsHard (WB : ℕ) →
    ∀ U S : ℕ, S ≤ 2 ^ 64 → L.AdvantageAtMost U S fun T h =>
      L.totalCost U S T h * L.perStep WA WB U U S h + S ^ 2 / 2 ^ 318 + seedTerm U T h

/-- If decoding is hard at the cost 2^a for each key and at 2^b for each ciphertext, then an attack does
no better than key search. -/
def MatchesKeySearchAt (a b : ℝ) : Prop :=
  ∀ U S : ℕ, U ≤ 2 ^ 10 → S ∈ Ioc 0 (2 ^ 20) →
    L.problem.IsHard (U * 2 ^ a) → L.problem.IsHard (S * 2 ^ b) →
    L.AdvantageAtMost U S fun T h => L.totalCost U S T h / 2 ^ L.lam

/-- **The main theorem for many keys and ciphertexts**, with the round figures of Theorem 5.1. -/
def ManyKeysMatchKeySearch (keys ciphertexts : ℕ) (W : ℝ) : Prop :=
  L.problem.IsHard W → ∀ (X : L.params.Implementation) (U S : ℕ), U ≤ keys → S ≤ ciphertexts →
    ∀ (recipient : Fin S → Fin U) (E : L.params.ManyKeyAttacker U S (2 ^ 14) L.d),
      X.manyKeyAdvantage recipient (World.Accepts E) ≤ (E.cost + L.G + 2 ^ 37 * (U + S)) / 2 ^ L.lam

/-! ## With corruptions -/

/-- The attacker's cost with the overheads, if a decapsulation query costs `d`. The paper has 2^11 in
place of 2^12, and neither the 3 nor κ h, which is less than d / 250. -/
def networkCost (U S T h d : ℕ) : ℕ :=
  T + 3 + L.G + S * (L.GS + d + L.params.κ * h) + U * (2 * L.GU + 2 ^ 12)

/-- Every attacker on the network has advantage at most `bound T h d`. A hash query costs her 2^13
more than `h` for the tables of the solver, and another 2^13 for those of the master seeds. -/
def NetworkAdvantageAtMost {U S : ℕ} (net : Network U S) (bound : (T h d : ℕ) → ℝ) : Prop :=
  ∀ (X : L.params.Implementation) (h d : ℕ), 2 ^ 14 ≤ h →
    L.price (h + 2 ^ 13) + Fintype.card (L.params.KeyPosition ⊕ L.params.CiphertextPosition) ≤ d →
    ∀ E : L.params.NetworkAttacker U S (h + 2 ^ 13 + 2 ^ 13) d,
      X.manyKeyAdvantage net.recipient (net.Accepts E) ≤ bound E.cost h d

/-- **The general bound with corruptions.** Only the `N` targets and their `V` recipients count against
the assumed costs. The bound on `U` leaves one index unused. -/
def GeneralBoundWithCorruptions : Prop :=
  ∀ WA ∈ Ioc 0 L.Wmax, ∀ WB ∈ Ioc 0 L.Wmax, L.problem.IsHard (WA : ℕ) → L.problem.IsHard (WB : ℕ) →
    ∀ (U S : ℕ) (net : Network U S), U < 2 ^ 128 → S ≤ 2 ^ 64 →
      let N := #net.targets
      let V := #(net.targets.image net.recipient)
      L.NetworkAdvantageAtMost net fun T h d =>
        L.networkCost U S T h d * (L.perStep WA WB U V N h + U / 2 ^ 325) + S ^ 2 / 2 ^ 317 +
          seedTerm U T h

/-- The costs 2^a for each recipient of a target and 2^b for each target suffice to match key search. -/
def MatchesKeySearchWithCorruptionsAt (a b : ℝ) : Prop :=
  ∀ (U S : ℕ) (net : Network U S), U ≤ 2 ^ 40 → S ≤ 2 ^ 64 →
    let N := #net.targets
    let V := #(net.targets.image net.recipient)
    V ≤ 2 ^ 10 → N ∈ Ioc 0 (2 ^ 20) →
    L.problem.IsHard (V * 2 ^ a) → L.problem.IsHard (N * 2 ^ b) →
    L.NetworkAdvantageAtMost net fun T h d => L.networkCost U S T h d / 2 ^ L.lam

end ManyKeyLevel

/-! ## The theorems -/

/-- Theorem 14.1(a) and (c). Part (b) is `EveryKeyRarelyFails`. -/
def FailuresForManyKeys : Prop :=
  ∀ L ∈ [manyKeyLevel1, manyKeyLevel3, manyKeyLevel5], L.WorstKeyRarelyFails

/-- Theorem 18.1(a). -/
def AttackersOnManyKeys : Prop :=
  manyKeyLevel1.GeneralBound ∧ manyKeyLevel1.MatchesKeySearchAt 169.1 165.1 ∧
  manyKeyLevel3.GeneralBound ∧ manyKeyLevel3.MatchesKeySearchAt 234.9 230.1 ∧
  manyKeyLevel5.GeneralBound ∧ manyKeyLevel5.MatchesKeySearchAt 300.4 296.2

/-- Theorem 18.1(b). -/
def AttackersWithCorruptions : Prop :=
  manyKeyLevel1.GeneralBoundWithCorruptions ∧
    manyKeyLevel1.MatchesKeySearchWithCorruptionsAt 169.1 165.1 ∧
  manyKeyLevel3.GeneralBoundWithCorruptions ∧
    manyKeyLevel3.MatchesKeySearchWithCorruptionsAt 234.9 230.1 ∧
  manyKeyLevel5.GeneralBoundWithCorruptions ∧
    manyKeyLevel5.MatchesKeySearchWithCorruptionsAt 300.4 296.2

/-- The second row of Corollary 18.2. Its margins are in `ClassicalMargins`. -/
def ManyKeysAndCiphertexts : Prop :=
  manyKeyLevel1.ManyKeysMatchKeySearch (2 ^ 10) (2 ^ 20) (2 ^ (185.1 : ℝ)) ∧
  manyKeyLevel3.ManyKeysMatchKeySearch (2 ^ 10) (2 ^ 20) (2 ^ (250.1 : ℝ)) ∧
  manyKeyLevel5.ManyKeysMatchKeySearch (2 ^ 10) (2 ^ 20) (2 ^ (316.2 : ℝ))

/-- The third row of Corollary 18.2, with 2^20 ciphertexts for each key, and its margins. -/
def VeryManyKeys : Prop :=
  manyKeyLevel1.ManyKeysMatchKeySearch (2 ^ 26) (2 ^ 46) (2 ^ 215) ∧ classicalLevel1.HasMargin (2 ^ 215) 31 ∧
  manyKeyLevel3.ManyKeysMatchKeySearch (2 ^ 26) (2 ^ 46) (2 ^ 280) ∧ classicalLevel3.HasMargin (2 ^ 280) 50 ∧
  manyKeyLevel5.ManyKeysMatchKeySearch (2 ^ 18) (2 ^ 38) (2 ^ 340) ∧ classicalLevel5.HasMargin (2 ^ 340) 86

/-! ## Tests of the two games -/

/-- An attacker in the usual game is one on a single key, with the same cost and advantage. -/
def OneKeyIsTheUsualGame : Prop :=
  ∀ (P : Params) (X : P.Implementation) (S h d : ℕ)
    (E : ClassicalProgram (P.attackerQueries h d) (P.Challenge S) Unit),
    ∃ E' : P.ManyKeyAttacker 1 S h d,
      E'.cost = E.cost ∧ X.manyKeyAdvantage 0 (World.Accepts E') = X.advantage E.accepts

/-- The game with corruptions can be won, by a program that tries every message. -/
def NetworkGameCanBeWon : Prop :=
  ∀ P ∈ [shannonKEM1, shannonKEM3, shannonKEM5], ∀ (X : P.Implementation) (h d : ℕ),
    ∃ (net : Network 1 1) (E : P.NetworkAttacker 1 1 h d),
      99 / 100 ≤ X.manyKeyAdvantage net.recipient (net.Accepts E)

/-- In the game with corruptions, the queries return the real secrets. A program that tests one
ciphertext, reveals a key, corrupts a user and accepts is counted exactly if the tested ciphertext is a
target, the revealed key is another one, and the corrupted user is not its recipient. -/
def LegitimateRuns : Prop :=
  ∀ (P : Params) (U S h d : ℕ) (net : Network U S) (s s' : Fin S) (u : Fin U),
    (∀ w : World P U S, net.oracles (h := h) (d := d) w .test (net.index s) = w.challenge s ∧
      net.oracles (h := h) (d := d) w .reveal (net.index s') = w.key s' ∧
      net.oracles (h := h) (d := d) w .corrupt (net.userIndex u) = w.masterSeed u) ∧
    ∃ E : P.NetworkAttacker U S h d, ∀ w,
      queriesOf (net.oracles w) E.steps (.start (Function.uncurry w.user ⧺ Function.uncurry w.ciphertext)) =
        [⟨.test, net.index s⟩, ⟨.reveal, net.index s'⟩, ⟨.corrupt, net.userIndex u⟩] ∧
      (net.Accepts E w ↔ s ∈ net.targets ∧ s' ≠ s ∧ u ≠ net.recipient s)

end ShannonKEM.KEM
