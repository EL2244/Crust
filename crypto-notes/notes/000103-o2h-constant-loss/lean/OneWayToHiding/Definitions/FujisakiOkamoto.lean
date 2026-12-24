import OneWayToHiding.Definitions.Extractors

/-! # The Fujisaki–Okamoto transform (Section 15 of the paper)

An experiment is written as a nest of expectations: `(unif X).ex fun x => …` draws a uniform `x`. -/

noncomputable section
namespace OneWayToHiding
open Shared.Quantum
open scoped Classical
variable {a b : ℕ}

/-! ## Public-key encryption -/

/-- A scheme with messages `M`, randomness `R` and ciphertexts `C`. -/
structure Scheme : Type 1 where
  (PK SK M R C : Type)
  [finiteM : Finite M] [nonemptyM : Nonempty M] [finiteR : Finite R] [nonemptyR : Nonempty R] [finiteC : Finite C]
  gen : Law (PK × SK)
  enc : PK → M → R → C
  dec : SK → C → Option M

attribute [instance] Scheme.finiteM Scheme.nonemptyM Scheme.finiteR Scheme.nonemptyR Scheme.finiteC

/-- An IND-CPA attacker chooses two messages and keeps a state. Given the state and a ciphertext, it accepts with some
probability. -/
structure CPAAttacker (P : Scheme) : Type 1 where
  State : Type
  choose : P.PK → Law ((P.M × P.M) × State)
  accepts : State → P.C → ℝ

namespace Scheme
variable (P : Scheme)

/-- The correctness error δ of Hofheinz, Hövelmanns and Kiltz. -/
def error : ℝ := P.gen.ex fun k => ⨆ m, (unif P.R).pr fun r => P.dec k.2 (P.enc k.1 m r) ≠ some m

def cpaAdvantage (B : CPAAttacker P) : ℝ :=
  let game (which : P.M × P.M → P.M) : ℝ :=
    P.gen.ex fun k => (B.choose k.1).ex fun chosen => (unif P.R).ex fun r => B.accepts chosen.2 (P.enc k.1 (which chosen.1) r)
  |game Prod.fst - game Prod.snd|

/-- The advantage against one-wayness. `B pk c m` is the probability that the attacker, given `pk` and `c`, outputs `m`. -/
def owAdvantage (B : P.PK → P.C → P.M → ℝ) : ℝ :=
  P.gen.ex fun k => (unif P.M).ex fun m => (unif P.R).ex fun r => B k.1 (P.enc k.1 m r) m

end Scheme

/-! ## The transform with implicit rejection

The sender encrypts a uniform message m with the randomness G(m), and the key is a value of a second hash function H.
The two usual forms of the transform differ only in what is fed to H, so we treat them together. -/

structure Transform (P : Scheme) : Type 1 where
  /-- Keys, secret seeds, and inputs of H. -/
  (K Seed Point : Type)
  [finiteK : Finite K] [nonemptyK : Nonempty K] [finiteSeed : Finite Seed] [nonemptySeed : Nonempty Seed]
  [finitePoint : Finite Point]
  /-- What is hashed for a valid ciphertext and its message. -/
  accept : P.M → P.C → Point
  /-- What is hashed for an invalid ciphertext. -/
  reject : Seed → P.C → Point
  /-- The message that an input of H contains, if any. -/
  message : Point → Option P.M
  message_accept : ∀ m c, message (accept m c) = some m
  reject_injective : ∀ s c s' c', reject s c = reject s' c' → s = s' ∧ c = c'
  reject_eq_accept : ∀ s c m c', reject s c = accept m c' → c = c'

attribute [instance] Transform.finiteK Transform.nonemptyK Transform.finiteSeed Transform.nonemptySeed Transform.finitePoint

namespace Transform

/-- Definition 15.1: the key is H(m, c), and H(s, c) on rejection, where the seed s is a message. -/
def standard (P : Scheme) (K : Type) [Finite K] [Nonempty K] : Transform P where
  K := K
  Seed := P.M
  Point := P.M × P.C
  accept m c := (m, c)
  reject s c := (s, c)
  message x := some x.1
  message_accept := by simp
  reject_injective := by simp
  reject_eq_accept := by simp

/-- Corollary 15.7: the key is H(m), and an independent hash of (s, c) on rejection. -/
def messageOnly (P : Scheme) (K Seed : Type) [Finite K] [Nonempty K] [Finite Seed] [Nonempty Seed] : Transform P where
  K := K
  Seed := Seed
  Point := P.M ⊕ Seed × P.C
  accept m _ := .inl m
  reject s c := .inr (s, c)
  message := Sum.getLeft?
  message_accept := by simp
  reject_injective := by simp
  reject_eq_accept := by simp

variable {P : Scheme} (T : Transform P) (G : P.M → P.R) (H : T.Point → T.K) (pk : P.PK)

/-- Decapsulation decrypts, and checks by encrypting again. -/
def decaps (sk : P.SK) (seed : T.Seed) (c : P.C) : T.K :=
  match P.dec sk c with
  | some m => if P.enc pk m (G m) = c then H (T.accept m c) else H (T.reject seed c)
  | none => H (T.reject seed c)

/-- The reductions' function Ĥ, which gives a valid ciphertext `c` the key `F c` (Definition 15.4). -/
def simulatedHash (F : P.C → T.K) (x : T.Point) : T.K :=
  match T.message x with
  | some m => if x = T.accept m (P.enc pk m (G m)) then F (P.enc pk m (G m)) else H x
  | none => H x

end Transform

/-! ## Security against chosen ciphertexts -/

/-- A way to query a function from `X` to `Y` with bit strings. The string may also say which part of the value it wants, and
a malformed string may get a constant answer. The theorems hold for every encoding. -/
structure Encoding (a b : ℕ) (X Y : Type) where
  read : Bits a → X
  write : Bits a → Y → Bits b

def Encoding.oracle {X Y : Type} (e : Encoding a b X Y) (f : X → Y) : Oracle a b := fun z => e.write z (f (e.read z))

/-- The circuit `A` as an attacker on the transform. Her initial state depends in any way on the public key, the ciphertext and
the key that she is given. Her queries are hash queries, and her side queries are decapsulations. Both may be in
superposition. -/
structure Attack (A : Attacker a b) {P : Scheme} (T : Transform P) where
  start : P.PK → P.C → T.K → Ket (A.Qubit → Bool)
  start_isState : ∀ pk c key, IsState (start pk c key)
  hash : Encoding a b T.Point (Option P.R × T.K)
  decaps : Encoding a b P.C (Option T.K)

namespace Attack
variable {A : Attacker a b} {P : Scheme} {T : Transform P} (X : Attack A T)

/-- One hash query may return both H of its input and G of the message in it. -/
def hashOracle (G : P.M → P.R) (H : T.Point → T.K) : Oracle a b := X.hash.oracle fun x => ((T.message x).map G, H x)

/-- The decapsulation oracle refuses the challenge. -/
def decapsOracle (challenge : P.C) (D : P.C → T.K) : Oracle a b :=
  X.decaps.oracle fun c => if c = challenge then none else some (D c)

/-- The probability that she accepts when she is given the real key, or a uniform one. -/
def game (real : Bool) : ℝ :=
  P.gen.ex fun k => (unif T.Seed).ex fun seed => (unif (P.M → P.R)).ex fun G => (unif (T.Point → T.K)).ex fun H =>
  (unif P.M).ex fun m => (unif T.K).ex fun uniformKey =>
    let c := P.enc k.1 m (G m)
    A.accepts (X.start k.1 c (if real then H (T.accept m c) else uniformKey))
      (X.hashOracle G H) (X.decapsOracle c (T.decaps G H k.1 k.2 seed))

def ccaAdvantage : ℝ := |X.game true - X.game false|

/-! ## The reductions

Each of them runs an extractor on the simulated circuit. As in the paper, it has random functions G, H and F of its own. -/

/-- The simulated circuit. It uses no secret key, and a hash query is crucial if its message passes `test`. -/
def simulation (pk : P.PK) (c : P.C) (key : T.K) (G : P.M → P.R) (H : T.Point → T.K) (F : P.C → T.K)
    (test : P.M → Prop) : Environment A where
  start := X.start pk c key
  start_isState := X.start_isState pk c key
  O := X.hashOracle G (T.simulatedHash G H pk F)
  side := X.decapsOracle c F
  S := {z | ∃ m, T.message (X.hash.read z) = some m ∧ test m}

/-- The mean of `φ` over the simulation. The attacker's key is `F c` if `real` is set, and otherwise uniform. -/
def simulate (pk : P.PK) (c : P.C) (real : Bool) (test : P.M → Prop) (φ : Environment A → ℝ) : ℝ :=
  (unif (P.M → P.R)).ex fun G => (unif (T.Point → T.K)).ex fun H => (unif (P.C → T.K)).ex fun F =>
  (unif T.K).ex fun uniformKey => φ (X.simulation pk c (if real then F c else uniformKey) G H F test)

/-- Submit a uniform message `m` and the fixed message `m₁`. Run an extractor that tests for `m`, and accept if it reports.
It does so with probability `reports e` in the environment `e`. -/
def cpaReduction (m₁ : P.M) (reports : Environment A → ℝ) : CPAAttacker P where
  State := P.PK × P.M
  choose pk := (unif P.M).map fun m => ((m, m₁), pk, m)
  accepts state c := X.simulate state.1 c false (· = state.2) reports

/-- The hash queries that contain the message `m`. -/
def queriesAt (m : P.M) : Set (Bits a) := {z | T.message (X.hash.read z) = some m}

/-- Run an extractor that needs no test, and output the message in the query that it outputs. -/
def guessReduction (E : Extractor A) (pk : P.PK) (c : P.C) (m : P.M) : ℝ :=
  X.simulate pk c false (fun _ => False) fun e => E.outputs e (X.queriesAt m)

/-- The same for a deterministic scheme. A coin decides which key she gets, and the test encrypts and compares with `c`. -/
def findReduction (E : Extractor A) (pk : P.PK) (c : P.C) (m : P.M) : ℝ :=
  (unif Bool).ex fun real => X.simulate pk c real (fun m' => ∃ r, P.enc pk m' r = c) fun e => E.outputs e (X.queriesAt m)

end Attack

/-- The term ε₀ = 16 d q (δ + 1/|Seed|) for decryption errors and for guessing the seed. -/
def Transform.errorTerm {P : Scheme} (T : Transform P) (d q : ℕ) : ℝ := 16 * d * q * (P.error + 1 / Nat.card T.Seed)

end OneWayToHiding
