import Mathlib
import Shared.Complexity.Definitions.Classes
import Shared.Cryptography.Definitions.Levels
import Shared.Cryptography.Definitions.Transcripts

/-!
# Definitions

Non-interactive protocols (Section 5.1 of the paper), efficiency relative to an oracle, black-box constructions, and the
ideal key exchange (Section 5.2). The security parameter is `n`, and the parties are numbered from 0.

From the shared library:
* `Law α` is a distribution with finite support, with probabilities `pr` and expectations `ex`, and `law f` is the
  distribution of `f` at a uniform argument.
* `PolyTimeWith O f` says that `f` is computed in polynomial time with the oracle `O`: Turing machines compute the
  number of questions, each question from the earlier answers, and the output. A value `x` is written as the string
  `encode x`, of `codeLength x` bits, with numbers in unary. `poly c n` is `n ^ c + c`.
* `Negligible` is Mathlib's superpolynomial decay.
* A `QueryAlg` is an algorithm of which only the queries are counted, and `Agrees T l` says that the function `T` has
  the values that are listed in `l`.

The ideal key exchange and the random oracle are infinite objects, and their distributions are Mathlib's product
measures.
-/

noncomputable section

namespace NikeParties

open Complexity Filter MeasureTheory
open ProbabilityTheory (uniformOn)
open Cryptography (Negligible QueryAlg)

/-- Bit strings. -/
abbrev Word : Type := List Bool

/-- A uniform string of `n` bits. -/
def randomWord (n : ℕ) : Law Word := law fun bits : Fin n → Bool => List.ofFn bits

/-! ## Protocols -/

/-- The common reference string, and one message from each party. -/
abbrev Transcript (m : ℕ) : Type := Word × (Fin m → Word)

/-- A non-interactive protocol for `m` parties, at one value of the security parameter (Definition 5.1). The output of a
party lies in `K`, and is a key or a list of keys. -/
structure Protocol (m : ℕ) (K : Type) where
  /-- The common reference string. -/
  setup : Law Word
  /-- The message and the state of a party, given the reference string. -/
  gen : Fin m → Word → Law (Word × Word)
  /-- The output of a party, given its state and the transcript. -/
  derive : Fin m → Word → Transcript m → K

variable {m : ℕ} {K : Type}

namespace Protocol

/-- The transcript of an execution, and the outputs of all the parties. -/
def execution (P : Protocol m K) : Law (Transcript m × (Fin m → K)) :=
  P.setup.bind fun crs => (Law.pi fun i => P.gen i crs).map fun first =>
    let τ : Transcript m := (crs, fun i => (first i).1)
    (τ, fun i => P.derive i (first i).2 τ)

/-- The probability that two parties output different keys. -/
def error (P : Protocol m Word) : ℝ := P.execution.pr fun (_, key) => ∃ i j, key i ≠ key j

/-- The advantage of `D`, who is given the transcript, in telling the first party's key from `n` uniform bits. -/
def advantage [NeZero m] (P : Protocol m Word) (n : ℕ) (D : Transcript m × Word → Law Bool) : ℝ :=
  |(P.execution.bind fun (τ, key) => D (τ, key 0)).pr (· = true) -
    (P.execution.bind fun (τ, _) => (randomWord n).bind fun z => D (τ, z)).pr (· = true)|

/-- Every list has at least one key and at most `s`. -/
def HasListSize (P : Protocol m (List Word)) (s : ℕ) : Prop :=
  ∀ i state τ, P.derive i state τ ≠ [] ∧ (P.derive i state τ).length ≤ s

/-- The probability that some key is on every list. -/
def agreement (P : Protocol m (List Word)) : ℝ := P.execution.pr fun (_, list) => ∃ z, ∀ i, z ∈ list i

/-- The probability that the eavesdropper `E`, who sees the transcript, names a party and a key on that party's list. -/
def success (P : Protocol m (List Word)) (E : Transcript m → Law (Fin m × Word)) : ℝ :=
  P.execution.ex fun (τ, list) => (E τ).pr fun (j, z) => z ∈ list j

end Protocol

/-! ## Efficient algorithms relative to an oracle -/

/-- An oracle decides a language. Having the oracle `fun _ => false` is the same as having none. -/
abbrev Oracle : Type := Word → Bool

/-- Two oracles as one. The first bit of a query says which is meant. -/
def Oracle.join (A B : Oracle) : Oracle
  | [] => false
  | false :: w => A w
  | true :: w => B w

/-- A random oracle. Its answers are independent fair coins. -/
def randomOracle : Measure Oracle := Measure.infinitePi fun _ => uniformOn Set.univ

/-- Whether an algorithm may take advice. -/
inductive Uniformity
  | uniform
  | nonuniform

section
variable {X Y : Type} [Coded X] [Coded Y]

/-- `f n x` is computed from `1ⁿ` and `x` in polynomial time with the oracle `O`. A non-uniform algorithm also gets a
polynomial amount of advice for each `n`. The advice is arbitrary, so it may depend on the oracle. -/
def Efficient (O : Oracle) : Uniformity → (ℕ → X → Y) → Prop
  | .uniform, f => PolyTimeWith O fun p : ℕ × X => f p.1 p.2
  | .nonuniform, f => ∃ (g : Word × ℕ × X → Y) (advice : ℕ → Word) (c : ℕ),
      PolyTimeWith O g ∧ (∀ n, (advice n).length ≤ poly c n) ∧ ∀ n x, f n x = g (advice n, n, x)

/-- `f n x` is the distribution of the output of an efficient algorithm that tosses polynomially many coins. -/
def PPT (O : Oracle) (u : Uniformity) (f : ℕ → X → Law Y) : Prop :=
  ∃ (g : ℕ → X × Word → Y) (c : ℕ), Efficient O u g ∧
    ∀ n x, f n x = (randomWord (poly c (n + codeLength x))).map fun coins => g n (x, coins)

end

/-- All the algorithms of the protocol are efficient. -/
structure Protocol.IsEfficient [Coded K] (O : Oracle) (u : Uniformity) (P : ℕ → Protocol m K) : Prop where
  setup : PPT O u fun n (_ : Unit) => (P n).setup
  gen : ∀ i, PPT O u fun n => (P n).gen i
  derive : ∀ i, Efficient O u fun n (p : Word × Transcript m) => (P n).derive i p.1 p.2

/-- The three settings of the paper. In the mixed one, uniform parties face non-uniform attackers. -/
inductive Model
  | uniform
  | nonuniform
  | mixed

def Model.parties : Model → Uniformity
  | .uniform | .mixed => .uniform
  | .nonuniform => .nonuniform

def Model.attackers : Model → Uniformity
  | .uniform => .uniform
  | .nonuniform | .mixed => .nonuniform

/-! ## Non-interactive key exchange -/

/-- The keys have `n` bits, and the parties disagree with negligible probability. -/
def Correct (P : ℕ → Protocol m Word) : Prop :=
  (∀ n i state τ, ((P n).derive i state τ).length = n) ∧ Negligible fun n => (P n).error

/-- The distinguisher `D` has an advantage that is not negligible. -/
def Breaks [NeZero m] (D : ℕ → Transcript m × Word → Law Bool) (P : ℕ → Protocol m Word) : Prop :=
  ¬Negligible fun n => (P n).advantage n (D n)

/-- **A non-interactive key exchange relative to `O`** (Definition 5.2). -/
def IsNIKE [NeZero m] (O : Oracle) (M : Model) (P : ℕ → Protocol m Word) : Prop :=
  Protocol.IsEfficient O M.parties P ∧ Correct P ∧ ∀ D, PPT O M.attackers D → ¬Breaks D P

/-- There is a key exchange for `m` parties relative to `O`. -/
def NIKEExists (O : Oracle) (M : Model) (m : ℕ) [NeZero m] : Prop := ∃ P : ℕ → Protocol m Word, IsNIKE O M P

/-- The protocol has no reference string, and its parties always agree. -/
def Plain (P : ℕ → Protocol m Word) : Prop := ∀ n, (P n).setup = .pure [] ∧ (P n).error = 0

/-- Relative to `O`, every efficient protocol for `m` parties, with list size `s` and agreement probability `ρ`, has an
efficient eavesdropper who names one of the first `d` parties and succeeds with probability at least `(ρ / s) ^ e`,
less an inverse polynomial of our choice. -/
def EavesdroppingBound (O : Oracle) (M : Model) (m d : ℕ) (e : ℝ) : Prop :=
  ∀ (P : ℕ → Protocol m (List Word)) (s : ℕ → ℕ) (c : ℕ),
    Protocol.IsEfficient O M.parties P → (∀ n, (P n).HasListSize (s n)) →
    ∃ E : ℕ → Transcript m → Law (Fin m × Word), PPT O M.attackers E ∧ (∀ n τ, ∀ guess ∈ (E n τ).support, guess.1 < d) ∧
      ∀ᶠ n in atTop, ((P n).agreement / s n) ^ e - 1 / (n : ℝ) ^ c ≤ (P n).success (E n)

/-! ## Black-box constructions -/

/-- **A black-box construction** of key exchange for `m` parties from key exchange for `k`. The given protocol `P` and
the attacker `D` need not be efficient: they are run by calling the oracles `F` and `A`. The new protocol `P'` is
efficient given `F`, and the reduction `S` is efficient given `F` and `A`. The construction may insist on a plain
protocol, and need not produce one.

A fully black-box construction in the sense of Reingold, Trevisan and Vadhan is one of these, in which moreover the
machines for `P'` and `S` are the same for all `P` and `D`. -/
def BlackBoxConstruction (M : Model) (k m : ℕ) [NeZero k] [NeZero m] : Prop :=
  ∀ (F : Oracle) (P : ℕ → Protocol k Word), Protocol.IsEfficient F M.parties P → Correct P → Plain P →
    ∃ P' : ℕ → Protocol m Word, Protocol.IsEfficient F M.parties P' ∧ Correct P' ∧
      ∀ (A : Oracle) D, PPT A M.attackers D → Breaks D P' → ∃ S, PPT (F.join A) M.attackers S ∧ Breaks S P

/-- The same when the new protocol and the reduction may also query a random oracle `R`. For almost every `R`, the new
protocol has to be correct and the reduction has to work for all attackers. -/
def BlackBoxConstructionWithRandomOracle (M : Model) (k m : ℕ) [NeZero k] [NeZero m] : Prop :=
  ∀ (F : Oracle) (P : ℕ → Protocol k Word), Protocol.IsEfficient F M.parties P → Correct P → Plain P →
    ∀ᵐ R ∂randomOracle, ∃ P' : ℕ → Protocol m Word, Protocol.IsEfficient (F.join R) M.parties P' ∧ Correct P' ∧
      ∀ (A : Oracle) D, PPT A M.attackers D → Breaks D P' →
        ∃ S, PPT ((F.join R).join A) M.attackers S ∧ Breaks S P

/-! ## Keys that are used again -/

/-- A request to a party that it use its state again, with the messages of another group. -/
abbrev KeyRequest (m : ℕ) : Type := Fin m × (Fin m → Word)

/-- An active attacker is given the answers to its requests, a transcript and a key. -/
abbrev ActiveAttacker (m : ℕ) : Type := (KeyRequest m → Word) → Transcript m × Word → Law Bool

/-- The key that party `i` derives from its state when the other messages are replaced. Party `i` keeps its own message,
and gives no answer if the messages are those of the real execution in any order. -/
def Protocol.reveal (P : Protocol m Word) (crs : Word) (first : Fin m → Word × Word) : KeyRequest m → Word
  | (i, others) =>
    let messages := Function.update others i (first i).1
    if Finset.univ.image messages = Finset.univ.image fun j => (first j).1 then []
    else P.derive i (first i).2 (crs, messages)

/-- The advantage of `D` in telling the first party's key from `n` uniform bits, when the parties answer its
requests. -/
def Protocol.activeAdvantage [NeZero m] (P : Protocol m Word) (n : ℕ) (D : ActiveAttacker m) : ℝ :=
  let game (key : Word → Law Word) : Law Bool :=
    P.setup.bind fun crs => (Law.pi fun i => P.gen i crs).bind fun first =>
      let τ : Transcript m := (crs, fun i => (first i).1)
      (key (P.derive 0 (first 0).2 τ)).bind fun z => D (P.reveal crs first) (τ, z)
  |(game .pure).pr (· = true) - (game fun _ => randomWord n).pr (· = true)|

/-- The attacker tosses polynomially many coins. Efficient algorithms then compute the number of its requests, each
request from the earlier answers, and the verdict. -/
def ActivePPT (O : Oracle) (u : Uniformity) (D : ℕ → ActiveAttacker m) : Prop :=
  ∃ (A : ℕ → OracleAlgorithm ((Transcript m × Word) × Word) (KeyRequest m) Word Bool) (c : ℕ),
    (Efficient O u fun n => (A n).rounds) ∧ (Efficient O u fun n (p : _ × List Word) => (A n).query p.1 p.2) ∧
    (Efficient O u fun n (p : _ × List Word) => (A n).output p.1 p.2) ∧
    ∀ n R x, D n R x = (randomWord (poly c (n + codeLength x))).map fun coins => (A n).run R (x, coins)

/-- The active attacker `D` has an advantage that is not negligible. -/
def ActivelyBreaks [NeZero m] (D : ℕ → ActiveAttacker m) (P : ℕ → Protocol m Word) : Prop :=
  ¬Negligible fun n => (P n).activeAdvantage n (D n)

/-- The key of an execution stays secret when the parties use their states again in groups of the attacker's choice. -/
def IsReusable [NeZero m] (O : Oracle) (M : Model) (P : ℕ → Protocol m Word) : Prop :=
  ∀ D, ActivePPT O M.attackers D → ¬ActivelyBreaks D P

/-- A black-box construction whose reduction `S` may be an active attacker. -/
def BlackBoxConstructionFromReusable (M : Model) (k m : ℕ) [NeZero k] [NeZero m] : Prop :=
  ∀ (F : Oracle) (P : ℕ → Protocol k Word), Protocol.IsEfficient F M.parties P → Correct P → Plain P →
    ∃ P' : ℕ → Protocol m Word, Protocol.IsEfficient F M.parties P' ∧ Correct P' ∧
      ∀ (A : Oracle) D, PPT A M.attackers D → Breaks D P' →
        ∃ S, ActivePPT (F.join A) M.attackers S ∧ ActivelyBreaks S P

/-! ## The ideal key exchange -/

/-- An argument of the function `g`, which takes a private key to its public key, or of the function `f`, which takes a
set of public keys to their secret. -/
inductive Point
  | g (x : Word)
  | f (Y : Finset Word)
deriving DecidableEq

/-- The values of `g` and `f`. -/
abbrev Table : Type := Point → Word

/-- A caller asks for the public key of `x`, or for the secret that this key shares with the other public keys `Y`. -/
inductive Query
  | pub (x : Word)
  | key (x : Word) (Y : Finset Word)

/-- Anyone can evaluate `g`. The secret of a set is given only for the private key of one of its members. -/
def Table.answer (T : Table) : Query → Word
  | .pub x => T (.g x)
  | .key x Y => T (.f (insert (T (.g x)) Y))

/-- The length of the value at a point. A private key of `n` bits has a public key of `3n` bits, and a set of at most
`k` strings of `3n` bits has a secret of `n` bits. Any other set has the empty string as its secret. -/
def Point.width (k : ℕ) : Point → ℕ
  | .g x => 3 * x.length
  | .f Y =>
    let n := Y.sup List.length / 3
    if Y.card ≤ k ∧ ∀ y ∈ Y, y.length = 3 * n then n else 0

/-- Every set of strings is an event. -/
scoped instance : MeasurableSpace Word := ⊤

/-- **The ideal key exchange for `k` parties.** Its values are uniform and independent. -/
def idealTable (k : ℕ) : Measure Table := Measure.infinitePi fun p => uniformOn {w | w.length = p.width k}

/-- A query is written as its private key, followed by its set of public keys if it has one. -/
def Query.fields : Query → Word × Option (Finset Word)
  | .pub x => (x, none)
  | .key x Y => (x, some Y)

instance : Coded Query := .comap Query.fields <| by rintro (_ | _) (_ | _) <;> simp [Query.fields]

open Classical in
/-- A function as an oracle: the language of the pairs `(x, i)` such that bit `i` of the code of `f x` is 1. -/
def bitsOf {X Y : Type} [Coded X] [Coded Y] (f : X → Y) : Oracle :=
  fun w => decide (∃ p : X × ℕ, encode p = w ∧ (encode (f p.1)).getD p.2 false)

/-- The oracle that holds the ideal key exchange with the values `T`, and a language `H`. -/
def world (T : Table) (H : Oracle) : Oracle := Oracle.join (bitsOf T.answer) H

/-! ## Counting queries

In Theorem 6.1 computation is free, and only the queries to the ideal key exchange are counted. -/

/-- A deterministic algorithm that queries the ideal key exchange. -/
abbrev Alg (α : Type) : Type := QueryAlg Query Word α

/-- A protocol whose algorithms query the ideal key exchange. The last argument of `setup` and of `gen` is a random tape
of `coins` bits. -/
structure OracleProtocol (m : ℕ) where
  coins : ℕ
  setup : Word → Alg Word
  gen : Fin m → Word → Word → Alg (Word × Word)
  derive : Fin m → Word → Transcript m → Alg (List Word)

/-- The protocol that results when the oracle has the values `T`. -/
def OracleProtocol.withTable (P : OracleProtocol m) (T : Table) : Protocol m (List Word) where
  setup := (randomWord P.coins).map fun tape => (P.setup tape).run T.answer
  gen i crs := (randomWord P.coins).map fun tape => (P.gen i crs tape).run T.answer
  derive i state τ := (P.derive i state τ).run T.answer

/-- The `2m + 1` algorithms have bounds on their numbers of queries whose sum is at most `N`. Every protocol that is
`N`-bounded in the sense of Definition 5.7, which counts bits, has this property if its algorithms stop at an answer of
the wrong length. -/
def OracleProtocol.AsksAtMost (P : OracleProtocol m) (N : ℕ) : Prop :=
  ∃ (a : ℕ) (b c : Fin m → ℕ), a + ∑ i, (b i + c i) ≤ N ∧ (∀ tape, (P.setup tape).AtMost a) ∧
    (∀ i crs tape, (P.gen i crs tape).AtMost (b i)) ∧ ∀ i state τ, (P.derive i state τ).AtMost (c i)

end NikeParties
