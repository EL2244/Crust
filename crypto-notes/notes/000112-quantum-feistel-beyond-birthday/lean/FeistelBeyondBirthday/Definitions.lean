import Shared.Cryptography.Definitions.Feistel
import Shared.Probability.Definitions
import Shared.Quantum.Definitions.Queries

/-! # Feistel networks, quantum attackers and independence

Everything that the statements need, apart from Mathlib and three shared notions: a finite probability distribution (`Law`), a
quantum query algorithm (`QueryAlgorithm`) and a balanced round (`feistelRound`). -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Shared.Quantum

/-! ## Networks -/

/-- A word of `b` bits. The sum of two words is their XOR. -/
abbrev Word (b : ℕ) := Fin b → ZMod 2

/- A balanced round with the table `f` is `feistelRound f`, which sends `(x, y)` to `(y, x + f y)`. The right half picks an entry,
which is added to the left half, and the halves change places. -/
export Cryptography (feistelRound)

/-- A contracting round on `n + 1` words. The last `n` words pick an entry, which is added to the first word, and the words
rotate. -/
def contractingRound {G : Type} [AddCommGroup G] {n : ℕ} (f : (Fin n → G) → G) : Perm (Fin (n + 1) → G) where
  toFun x := Fin.snoc (Fin.tail x) (x 0 + f (Fin.tail x))
  invFun y := Fin.cons (y (Fin.last n) - f (Fin.init y)) (Fin.init y)
  left_inv x := by simp
  right_inv y := by simp

section Networks
variable {Table V : Type} {r : ℕ}

/-- The first `h` rounds of a network. The key consists of one table for each round. -/
def firstRounds (round : Table → Perm V) (key : Fin r → Table) : ℕ → Perm V
  | 0 => 1
  | h + 1 => (if hr : h < r then round (key ⟨h, hr⟩) else 1) * firstRounds round key h

/-- The network of all `r` rounds. -/
def network (round : Table → Perm V) (key : Fin r → Table) : Perm V := firstRounds round key r

end Networks

/-- The balanced Feistel network with `r` independent, uniformly random tables. A table has `B = 2 ^ b` entries. -/
def balanced (b r : ℕ) : Law (Perm (Word b × Word b)) :=
  (unif (Fin r → Word b → Word b)).map (network feistelRound)

/-- The contracting Feistel network on `n + 1` words, with `r` independent, uniformly random tables. -/
def contracting (b n r : ℕ) : Law (Perm (Fin (n + 1) → Word b)) :=
  (unif (Fin r → (Fin n → Word b) → Word b)).map (network contractingRound)

/-- The entry that the plaintext `x` reads in round `h` of a balanced network. Rounds are counted from 0. -/
def entry {G : Type} [AddCommGroup G] {r : ℕ} (key : Fin r → G → G) (h : ℕ) (x : G × G) : G :=
  (firstRounds feistelRound key h x).2

/-- A key of a balanced network is *good* if, in every set of at most `D` plaintexts, some member reads some entry alone.
The paper's subnetwork consists of these rounds and two more. -/
def IsGoodKey {G : Type} [AddCommGroup G] {r : ℕ} (D : ℝ) (key : Fin r → G → G) : Prop :=
  ∀ T : Finset (G × G), T.Nonempty → T.card ≤ D → ∃ x ∈ T, ∃ h < r, ∀ x' ∈ T, x' ≠ x → entry key h x' ≠ entry key h x

/-! ## Quantum attackers -/

section Attackers
variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

/-- An attacker encrypts and decrypts in superposition: a query maps |0, x, w⟩ to |0, x, w + π x⟩ and |1, x, w⟩ to
|1, x, w + π⁻¹ x⟩. Time and memory are unlimited. -/
abbrev Attacker (V : Type) [Fintype V] [DecidableEq V] := QueryAlgorithm ((Bool × V) × V) Bool

/-- The probability that `A` accepts a permutation drawn from `μ`. -/
def accepts (A : Attacker V) (μ : Law (Perm V)) : ℝ := μ.ex fun π => A.acceptance (standardOracle (bothWays π))

/-- The advantage of `A` in telling the cipher `μ` from a uniformly random permutation. -/
def advantage (A : Attacker V) (μ : Law (Perm V)) : ℝ := |accepts A μ - accepts A (unif (Perm V))|

/-- No attacker with at most `Q` quantum queries has an advantage above `δ`. -/
def Resists (μ : Law (Perm V)) (Q δ : ℝ) : Prop := ∀ A : Attacker V, A.queries ≤ Q → advantage A μ ≤ δ

end Attackers

/-! ## Exact independence -/

section Independence
variable {Key V : Type} [Fintype V]

/-- The random permutation `ν` is `D`-wise independent: it sends any `j ≤ D` distinct points to uniformly random distinct
points. -/
def WiseIndependent (D : ℕ) (ν : Law (Perm V)) : Prop :=
  ∀ j ≤ D, ∀ x y : Fin j → V, x.Injective → y.Injective →
    (ν.pr fun π => ∀ i, π (x i) = y i) = 1 / (Fintype.card V).descFactorial j

/-- Once bad keys of probability at most `δ` are discarded, no permutation is more than `1 + a` times as likely under the cipher
as it is under some exactly `D`-wise independent permutation. -/
def NearlyIndependent (keys : Law Key) (cipher : Key → Perm V) (D : ℕ) (δ a : ℝ) : Prop :=
  ∃ (good : Key → Prop) (ν : Law (Perm V)), 1 - δ ≤ keys.pr good ∧ WiseIndependent D ν ∧
    ∀ π, ((keys.cond good).map cipher).mass π ≤ (1 + a) * ν.mass π

end Independence

end FeistelBeyondBirthday
