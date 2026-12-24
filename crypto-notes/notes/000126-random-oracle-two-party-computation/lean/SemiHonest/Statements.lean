import SemiHonest.Definitions

/-!
# When does a random oracle help two-party computation?

| Does the oracle help? | Short inputs | Long inputs |
|-|-|-|
| Deterministic task | never | never |
| Randomized task | never | sometimes |

These answers come first. Then come the paper's theorems about each of them, with their parameters and examples. The last section
tests the model.
-/

noncomputable section
namespace SemiHonest
open Cryptography Shared

/-! ## The main results -/

/-- The oracle never helps with a deterministic task, even on long inputs. -/
def NeverIfDeterministic : Prop :=
  ∀ (X Y OA OB : ℕ → Type) (fA : ∀ κ, X κ → Y κ → OA κ) (fB : ∀ κ, X κ → Y κ → OB κ), Long X → Long Y →
    PossibleWithOracle (fun κ => evaluation (fA κ) (fB κ)) → PossibleWithoutOracle fun κ => evaluation (fA κ) (fB κ)

/-- The oracle never helps with a task on short inputs, even a randomized one. -/
def NeverIfShort : Prop :=
  ∀ (X Y OA OB : ℕ → Type) (F : ∀ κ, Task (X κ) (Y κ) (OA κ) (OB κ)), Short X → Short Y →
    PossibleWithOracle F → PossibleWithoutOracle F

/-- The oracle helps with the vote, which is randomized and has long inputs. -/
def Sometimes : Prop := Long Vote.Proposal ∧ Long Vote.Ballot ∧ PossibleWithOracle vote ∧ ¬ PossibleWithoutOracle vote

/-! ## The vote -/

abbrev VoteProtocol (κ : ℕ) := Protocol (Vote.Proposal κ) (Vote.Ballot κ) (Vote.Outcome κ) (Vote.Outcome κ)

/-- **Theorem 7.1(i).** With the oracle, the vote takes three messages and one query per party, all of `O(κ)` bits. No query
is asked twice, so the parties need no memory. The simulators do not program the oracle. -/
def VoteWithOracle : Prop :=
  ∀ κ, 32 ≤ κ → ∃ (P : VoteProtocol κ) (simA simB : _), P.messages = 3 ∧ P.QueriesAtMost 1 ∧
    (∀ H t, t.length = 3 → (∀ x r, (P.alice.asked 0 x r t H).length ≤ 1) ∧ ∀ y s, (P.bob.asked 1 y s t H).length ≤ 1) ∧
    Nat.card P.Message ≤ 2 ^ (8 * κ) ∧ Nat.card P.Point = 2 ^ κ ∧ P.width = 4 * κ ∧
    (∀ x o, P.OnlyQueries 1 (simA x o)) ∧ (∀ y o, P.OnlyQueries 1 (simB y o)) ∧
    ∀ T : ℕ, P.SimulatedBy (vote κ) T ((T + 3) / 2 ^ κ) simA simB

/-- **Theorem 7.1(ii).** Without an oracle the vote is impossible, with any number of messages. -/
def VoteWithoutOracle : Prop :=
  ∀ κ, 32 ≤ κ → ∀ P : VoteProtocol κ, P.NoOracle → ¬ P.Secure (vote κ) 0 (1 / 128)

/-! ## Deterministic functions -/

/-- The conclusion of Theorem 8.2, with the constant `C`, for the functions `fA` and `fB` on the set `dom` of pairs of
`n`-bit inputs. A protocol with `R` messages and `k` queries, whose errors are below a fixed power of `δ / nR`, can be replaced
by a perfectly correct and `δ`-private one that has no oracle and sends `O(nR² + log (1 / δ))` bits. -/
def OracleRemovable (C : ℕ) {n : ℕ} {OA OB : Type} (dom : Set (Word n × Word n))
    (fA : Word n → Word n → OA) (fB : Word n → Word n → OB) : Prop :=
  ∀ (P : Protocol (Word n) (Word n) OA OB) (k : ℕ) (δ : ℝ), 1 ≤ n → 1 ≤ k → 0 < δ → δ < 1 →
    let R : ℝ := P.messages
    let K : ℝ := (2 * n * R / δ) ^ C
    P.QueriesAtMost k → P.Correct dom fA fB (1 / K) → P.Private dom fA fB ⌊k ^ 2 * K⌋₊ (1 / K) →
    ∃ Q : Protocol (Word n) (Word n) OA OB, Q.NoOracle ∧ Q.Correct dom fA fB 0 ∧ Q.Private dom fA fB 0 δ ∧
      Q.SendsAtMost (C * (n * R ^ 2 + Real.log (1 / δ)))

/-- **Theorem 8.2**, for total functions and, as in Remark 8.20, for partial ones. -/
def CommonOutput : Prop :=
  ∃ C, ∀ (n : ℕ) (O : Type) (dom : Set (Word n × Word n)) (f : Word n → Word n → O), OracleRemovable C dom f f

/-- **Corollary 8.21.** The same holds when the parties learn different total functions. -/
def DifferentOutputs : Prop :=
  ∃ C, ∀ (n : ℕ) (OA OB : Type) (fA : Word n → Word n → OA) (fB : Word n → Word n → OB), OracleRemovable C .univ fA fB

/-- The conclusion of Corollary 8.3. Protocols of polynomial cost and negligible errors can be replaced by perfectly correct
ones that have no oracle, polynomial communication and a negligible loss of privacy. -/
def OracleRemovableAsymptotically {X Y OA OB : ℕ → Type} (dom : ∀ κ, Set (X κ × Y κ))
    (fA : ∀ κ, X κ → Y κ → OA κ) (fB : ∀ κ, X κ → Y κ → OB κ) : Prop :=
  ∀ P, ComputesPrivately P dom fA fB →
    ∃ (Q : ∀ κ, Protocol (X κ) (Y κ) (OA κ) (OB κ)) (c : ℕ → ℕ) (δ : ℕ → ℝ), PolyBounded c ∧ Negligible δ ∧
      ∀ κ, (Q κ).NoOracle ∧ (Q κ).SendsAtMost (c κ) ∧
        (Q κ).Correct (dom κ) (fA κ) (fB κ) 0 ∧ (Q κ).Private (dom κ) (fA κ) (fB κ) 0 (δ κ)

/-- **Corollary 8.3**, for a common output, possibly partial, and for two different total functions. -/
def DeterministicAsymptotically : Prop :=
  ∀ X Y : ℕ → Type, Long X → Long Y →
    (∀ (O : ℕ → Type) dom (f : ∀ κ, X κ → Y κ → O κ), OracleRemovableAsymptotically dom f f) ∧
    ∀ (OA OB : ℕ → Type) (fA : ∀ κ, X κ → Y κ → OA κ) (fB : ∀ κ, X κ → Y κ → OB κ),
      OracleRemovableAsymptotically (fun _ => .univ) fA fB

/-! ## Decomposable tables

The model gives back three known theorems. On long inputs in general, being decomposable is neither necessary nor sufficient
for having a protocol. -/

/-- **The theorem of Kushilevitz and Beaver** (Section 3.1). The tables with perfectly private protocols are exactly the
decomposable ones. -/
def PerfectIffDecomposable : Prop :=
  ∀ (X Y O : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] (f : X → Y → O),
    (∃ P : Protocol X Y O O, P.Perfect f) ↔ Decomposable f

/-- **The theorem of Mahmoody, Maji and Prabhakaran**, as recovered in Section 8.9. On short inputs, two functions can be computed
with the oracle exactly if, for all large `κ`, they have a protocol with no oracle and no error. -/
def ShortIffPerfect : Prop :=
  ∀ (X Y OA OB : ℕ → Type) (fA : ∀ κ, X κ → Y κ → OA κ) (fB : ∀ κ, X κ → Y κ → OB κ), Short X → Short Y →
    (PossibleWithOracle (fun κ => evaluation (fA κ) (fB κ)) ↔
      ∀ᶠ κ in .atTop, ∃ P : Protocol (X κ) (Y κ) (OA κ) (OB κ), P.NoOracle ∧ P.Secure (evaluation (fA κ) (fB κ)) 0 0)

/-- For a common output, this happens exactly if the table is decomposable for all large `κ`. -/
def ShortIffDecomposable : Prop :=
  ∀ (X Y O : ℕ → Type) (f : ∀ κ, X κ → Y κ → O κ), Short X → Short Y →
    (PossibleWithOracle (fun κ => evaluation (f κ) (f κ)) ↔ ∀ᶠ κ in .atTop, Decomposable (f κ))

/-- **The zero-one law of Chor and Kushilevitz**, with the oracle (Section 8.9). A Boolean function of long inputs can be computed
exactly if it has the form `g x ⊕ h y` for all large `κ`. -/
def BooleanIffXor : Prop :=
  ∀ (X Y : ℕ → Type) (f : ∀ κ, X κ → Y κ → Bool), Long X → Long Y →
    (PossibleWithOracle (fun κ => evaluation (f κ) (f κ)) ↔
      ∀ᶠ κ in .atTop, ∃ (g : X κ → Bool) (h : Y κ → Bool), ∀ x y, f κ x y = (g x ^^ h y))

/-- **Example 8.18.** The cycle is not decomposable, so by the theorem of Kushilevitz and Beaver it has no perfectly private
protocol. Yet with `O(n)` bits the loss of privacy is exponentially small. This is why Theorem 8.2 allows a loss. -/
def CycleNearlyPrivate : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → ¬ Decomposable (@cycle (2 ^ n)) ∧
    ∃ P : Protocol (Fin (2 ^ n)) _ _ _, P.NoOracle ∧ P.Correct .univ cycle cycle 0 ∧
      P.Private .univ cycle cycle 0 (4 / 2 ^ n) ∧ P.SendsAtMost (C * n)

/-- **Example 8.19.** The auction is decomposable, and counting up through the `N` prices is a perfectly private protocol for it.
No such protocol can avoid counting, however long its messages are. -/
def AuctionByCounting : Prop :=
  ∀ N, 1 ≤ N → Decomposable (@auction N) ∧
    (∃ P : Protocol (Fin N) (Fin N) ℕ ℕ, P.Perfect auction ∧ P.SendsAtMost (2 * N)) ∧
    ∀ P : Protocol (Fin N) (Fin N) ℕ ℕ, P.Perfect auction → 2 * (N - 1) ≤ P.messages

/-- **Example 8.19, continued.** On bids of `n` bits, the auction cannot be performed even with the oracle, under either
definition of security. -/
def AuctionImpossible : Prop :=
  (¬ ∃ P, ComputesPrivately P (fun _ => .univ) (fun n => @auction (2 ^ n)) fun _ => auction) ∧
    ¬ PossibleWithOracle fun n => evaluation (@auction (2 ^ n)) auction

/-! ## Randomized tasks with short inputs

The paper states Theorem 9.2 and Corollary 9.3 for an oracle with answers of one bit, and notes that answers of `w` bits
multiply `k` by `w`. They are stated here for every `w`. -/

/-- **Theorem 9.1.** On short inputs the oracle can be removed without adding a single message. -/
def ShortInputs : Prop :=
  ∀ (X Y OA OB : ℕ → Type) (F : ∀ κ, Task (X κ) (Y κ) (OA κ) (OB κ)), Short X → Short Y →
    ∀ P, Performs P F → ∃ (Q : ∀ κ, Protocol (X κ) (Y κ) (OA κ) (OB κ)) (δ : ℕ → ℝ), Negligible δ ∧
      ∀ κ, (Q κ).NoOracle ∧ (Q κ).messages = (P κ).messages ∧ (Q κ).Secure (F κ) 0 (δ κ)

/-- **Theorem 9.2.** Every protocol `P` on short inputs, secure or not, has an imitation `Q` with as many messages and no
oracle. The outputs of `Q` look like the two views in `P`. Its transcript looks like what an eavesdropper, Eve, makes of the
transcript of `P` with polynomially many queries, and the original messages can be read off from that. -/
def Imitation : Prop :=
  ∃ C : ℕ, ∀ (X Y OA OB : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] (P : Protocol X Y OA OB) (k w L : ℕ) (ε : ℝ),
    1 ≤ k → 1 ≤ w → P.QueriesAtMost k → P.width ≤ w → Nat.card X ≤ L → Nat.card Y ≤ L → 0 < ε → ε ≤ 1 →
    ∃ (Q : Protocol X Y P.alice.View P.bob.View) (read : Q.Message → P.Message)
      (eve : List P.Message → Law (QueryAlg P.Point (Word P.width) (List Q.Message))),
      Q.NoOracle ∧ Q.messages = P.messages ∧
      (∀ t, t.length = P.messages → ∀ E ∈ (eve t).support,
        E.AtMost ⌊C * (k * w * P.messages * L / ε) ^ 21⌋₊ ∧ ∀ H, (E.run H).map read = t) ∧
      ∀ x y, Close ε
        ((P.execute x y).bind fun e => (eve e.transcript).map fun E => (E.run e.oracle, e.viewA, e.viewB))
        ((Q.execute x y).map fun e => (e.transcript, e.outputs))

/-- **Corollary 9.3.** The imitation of a secure protocol is secure. -/
def SecureImitation : Prop :=
  ∃ C : ℕ, ∀ (X Y OA OB : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] (P : Protocol X Y OA OB) (k w L : ℕ) (ε : ℝ),
    1 ≤ k → 1 ≤ w → P.QueriesAtMost k → P.width ≤ w → Nat.card X ≤ L → Nat.card Y ≤ L → 0 < ε → ε ≤ 1 →
    ∀ (F : Task X Y OA OB) (δ : ℝ), P.Secure F ⌊C * (k * w * P.messages * L / ε) ^ 21⌋₊ δ →
      ∃ Q : Protocol X Y OA OB, Q.NoOracle ∧ Q.messages = P.messages ∧ Q.Secure F 0 (δ + ε)

/-! ## Tests of the model -/

/-- With no point to query, looking alike is being close in statistical distance. -/
def NoOracleIsStatistical : Prop :=
  ∀ (Z V α : Type) (T : ℕ) (δ : ℝ) (μ ν : Law ((Z → V) × α)), IsEmpty Z → (LookAlike T δ μ ν ↔ Close δ μ ν)

/-- Coins do not help a distinguisher. -/
def CoinsDoNotHelp : Prop :=
  ∀ (Z V α : Type) (T : ℕ) (δ : ℝ) (μ ν : Law ((Z → V) × α)), LookAlike T δ μ ν →
    ∀ D : α → Law (QueryAlg Z V Bool), (∀ a, ∀ d ∈ (D a).support, d.AtMost T) →
      |(μ.ex fun w => (D w.2).pr (·.run w.1 = true)) - ν.ex fun w => (D w.2).pr (·.run w.1 = true)| ≤ δ

/-- For a deterministic task, Definitions 6.1 and 8.1 agree, up to a factor of 2 in the error. -/
def SecurityIsPrivacy : Prop :=
  ∀ (X Y OA OB : Type) (P : Protocol X Y OA OB) (fA : X → Y → OA) (fB : X → Y → OB) (T : ℕ) (ε δ : ℝ),
    (P.Secure (evaluation fA fB) T δ → P.Correct .univ fA fB δ ∧ P.Private .univ fA fB T (2 * δ)) ∧
    (P.Correct .univ fA fB ε → P.Private .univ fA fB T δ → P.Secure (evaluation fA fB) T (ε + δ))

/-- What is possible without the oracle is possible with it. So "never" says that the two notions coincide. -/
def OracleNeverHurts : Prop :=
  ∀ (X Y OA OB : ℕ → Type) (F : ∀ κ, Task (X κ) (Y κ) (OA κ) (OB κ)), PossibleWithoutOracle F → PossibleWithOracle F

end SemiHonest
