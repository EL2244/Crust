import Mathlib
import Shared.Cryptography.Definitions.Encodings
import Shared.Cryptography.Definitions.KeyAgreement

/-!
# Ciphers whose keys compose, and what may be assumed of them

The paper writes `x g` for the encryption of the block `x` under the key `g`. Here it is `g • x`, so the law of
composition reads `h • g • x = (h * g) • x`, where `h * g` is the permutation "first `g`, then `h`".

Probability (`Law`), circuits (`HasCirc`, `≈[S, ε]`), polynomial time (`Efficient`, `Samplable`) and key agreement
(`KeyAgreementIn`) are those of the shared library.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography

/-! ## Ciphers -/

/-- The permutations of `n` letters. Machines and circuits see a permutation as its table of values. -/
abbrev Key (n : ℕ) : Type := Equiv.Perm (Fin n)

/-- The even permutations of `n` letters. -/
abbrev EvenKey (n : ℕ) : Type := alternatingGroup (Fin n)

/-- A cipher whose keys compose like the elements of `G` is an action of `G` on a set of bit strings. The set need not
be easy to recognize, and different keys may act alike. -/
structure Cipher (G : Type) [Group G] where
  length : ℕ
  blocks : Set (Str length)
  action : MulAction G blocks

/-- Machines and circuits see a block as the string that it is. -/
abbrev Cipher.Block {G : Type} [Group G] (C : Cipher G) : Type := {x : Str C.length // x ∈ C.blocks}

instance Cipher.mulAction {G : Type} [Group G] (C : Cipher G) : MulAction G C.Block := C.action

/-- Blocks have polynomial length, and one machine encrypts a block under a key in polynomial time. -/
structure Cipher.IsEfficient {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Coded (G n)] (C : ∀ n, Cipher (G n)) : Prop where
  length : PolyTime fun n => (C n).length
  encrypt : Efficient fun n (p : G n × (C n).Block) => p.1 • p.2

/-! ## Known plaintexts -/

variable (G : Type) {X : Type} [Group G] [Finite G] [MulAction G X]

/-- The encryption of `x` under a uniform key. This is the uniform distribution on the orbit of `x`. -/
def randomEncryption (x : X) : Law X := law fun g : G => g • x

/-- The plaintexts of the main theorem: a block is drawn from `ν`, and then encrypted under a uniform key. -/
def plaintexts (ν : Law X) : Law X := ν.bind (randomEncryption G)

variable {G} in
/-- `t` independent plaintexts from `μ`, each with its ciphertext under the key `g`. -/
def knownPairs (μ : Law X) (t : ℕ) (g : G) : Law (Fin t → X × X) := (μ.map fun y => (y, g • y)).iid (Fin t)

variable {G} in
/-- The attacker `A` sees `t` known pairs under a uniform key, and names a key. This is the probability that her key
encrypts a fresh plaintext as the real key does. -/
def recoveryRate (μ : Law X) {t : ℕ} (A : (Fin t → X × X) → G) : ℝ :=
  (unif G).ex fun g => (knownPairs μ t g).ex fun pairs => μ.pr fun y => A pairs • y = g • y

/-! ## Three assumptions -/

variable [Bits X]

/-- The paper's KR(t; S): given `t` known pairs, no circuit of size `S` finds a working key half of the time. -/
def ResistsKeyRecovery [Bits G] (μ : Law X) (t S : ℕ) : Prop :=
  ∀ A : (Fin t → X × X) → G, HasCirc A S → recoveryRate μ A < 1 / 2

/-- The ciphertexts of `t` random plaintexts look like `t` fresh plaintexts (Definition 6.2). -/
def PseudorandomOn (μ : Law X) (t S : ℕ) (ε : ℝ) : Prop :=
  (unif G).bind (knownPairs μ t) ≈[S, ε] (μ.prod μ).iid (Fin t)

/-- Keys cannot be compared: two known pairs under one key look like two known pairs under independent keys. On one
orbit this is the same as being pseudorandom on two plaintexts. -/
def ResistsComparison (μ : Law X) (S : ℕ) (ε : ℝ) : Prop :=
  (unif G).bind (knownPairs μ 2) ≈[S, ε] (μ.bind fun y => law fun g : G => (y, g • y)).iid (Fin 2)

/-! ## Random draws -/

/-- One machine, given `a` and `k`, draws from `μ a` up to an error of `2⁻ᵏ` in polynomial time. The paper treats such
draws as exact. Every `Samplable` distribution is one, and so is a uniform permutation. -/
def Drawable {α : Type} [Coded α] {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ ρ : ∀ a, ℕ → Law (Y a), PPT ρ ∧ ∀ a k, Close (1 / 2 ^ k) (ρ a k) (μ a)

/-- A draw from `ν` satisfies `P`, except with probability `ε`. -/
def NearlyAll {Y : Type} (ν : Law Y) (ε : ℝ) (P : Y → Prop) : Prop := (ν.pr fun y => ¬P y) ≤ ε

/-! ## Security for as long as the cipher holds -/

/-- A level of security that is tied to an assumption `Hard n S` about keys of `n` letters and attackers of size `S`.
For some constant `c` and all large `n`: whenever the assumption holds against size `S ^ c` *at that same `n`*, the
parties' error and the advantage of attackers of size `S` are at most `1 / S`. Sizes beyond `2 ^ n` are left out, since
fair coins already cause errors of `2⁻ⁿ`.

This is what gives meaning to a number of messages. Mere security against polynomial size would not, because any
protocol can be run at a root of `n`. -/
def AsLongAs (Hard : ℕ → ℕ → Prop) : Level := fun Secure =>
  ∃ c > 0, ∀ᶠ n in Filter.atTop, ∀ S ≥ n, S ^ c ≤ 2 ^ n → Hard n (S ^ c) → Secure n S (1 / S)

end KeysThatCompose
