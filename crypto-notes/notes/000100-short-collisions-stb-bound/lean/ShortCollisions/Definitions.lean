import Shared.Cryptography.Definitions.Queries

/-!
# Adversaries with advice, and the four problems that they are set

Computation is free, and only two things are counted: the bits of advice and the queries to the oracle. A `QueryAlg` is a
decision tree of queries, and a `Law` is a finite probability distribution with `pr` for probability and `ex` for expectation.
-/

noncomputable section
namespace ShortCollisions
open Cryptography

/-! ## Auxiliary-input adversaries -/

/-- A problem about a random function table. -/
structure Game (Table Query Answer Challenge Output : Type) where
  /-- How the table is drawn. -/
  table : Law Table
  /-- How it answers queries. -/
  oracle : Table → Query → Answer
  /-- How the challenge is drawn. -/
  challenge : Table → Law Challenge
  /-- Which outputs solve the challenge. -/
  Wins : Table → Challenge → Output → Prop

/-- An `(S, T)`-adversary. -/
structure Adversary (Table Query Answer Challenge Output : Type) (S T : ℕ) where
  /-- The precomputation reads the whole table and keeps `S` bits. -/
  advice : Table → Fin S → Bool
  /-- The online algorithm receives those bits and the challenge, -/
  online : (Fin S → Bool) → Challenge → QueryAlg Query Answer Output
  /-- and makes at most `T` adaptive queries. -/
  atMost : ∀ z c, (online z c).AtMost T

namespace Game
variable {Table Query Answer Challenge Output : Type} (G : Game Table Query Answer Challenge Output)

/-- The probability, over the table and the challenge, that the adversary wins. -/
def success {S T : ℕ} (A : Adversary Table Query Answer Challenge Output S T) : ℝ :=
  G.table.ex fun F => (G.challenge F).pr fun c => G.Wins F c ((A.online (A.advice F) c).run (G.oracle F))

/-- The best success probability of an `(S, T)`-adversary whose two parts share random coins. -/
def advantage (S T : ℕ) : ℝ := ⨆ A : Law (Adversary Table Query Answer Challenge Output S T), A.ex G.success

end Game

/-! ## Short collisions -/

variable {V Block Digest : Type}

/-- A `B`-block collision: two distinct messages, of between `1` and `B` blocks each, with the same hash value. -/
def IsCollision (B : ℕ) (hash : List Block → Digest) (m m' : List Block) : Prop :=
  m ≠ m' ∧ (1 ≤ m.length ∧ m.length ≤ B) ∧ (1 ≤ m'.length ∧ m'.length ≤ B) ∧ hash m = hash m'

/-- Merkle–Damgård hashing with the compression function `H`. -/
def mdHash (H : V × Block → V) (salt : V) (message : List Block) : V :=
  message.foldl (fun v m => H (v, m)) salt

/-- Find a `B`-block collision for a uniform salt, when `H : [N] × [M] → [N]` is uniform. -/
def mdGame (N M B : ℕ) [NeZero N] :
    Game (Fin N × Fin M → Fin N) (Fin N × Fin M) (Fin N) (Fin N) (List (Fin M) × List (Fin M)) where
  table := unif _
  oracle H := H
  challenge _ := unif _
  Wins H salt m := IsCollision B (mdHash H salt) m.1 m.2

/-- The sponge. Its state has an outer part in the group `Block` and an inner part in `V`, and starts at `(0, salt)`. Each
block is added to the outer part before `π` is applied. The hash value is the last outer part. -/
def spongeHash [AddCommGroup Block] (π : Equiv.Perm (Block × V)) (salt : V) (message : List Block) : Block :=
  (message.foldl (fun state m => π (state.1 + m, state.2)) (0, salt)).1

/-- Find a `B`-block sponge collision for a uniform salt, with queries to a uniform permutation and to its inverse. -/
def spongeGame (G : Type) [AddCommGroup G] [Fintype G] (N B : ℕ) [NeZero N] :
    Game (Equiv.Perm (G × Fin N)) (Bool × (G × Fin N)) (G × Fin N) (Fin N) (List G × List G) where
  table := unif _
  oracle := bothWays
  challenge _ := unif _
  Wins π salt m := IsCollision B (spongeHash π salt) m.1 m.2

/-! ## Many targets -/

/-- Given the images of `D` independent uniform points under a uniform `f : [M] → [N]`, invert any one of them. -/
def inversionGame (N M D : ℕ) [NeZero N] [NeZero M] : Game (Fin M → Fin N) (Fin M) (Fin N) (Fin D → Fin N) (Fin M) where
  table := unif _
  oracle f := f
  challenge f := law fun (x : Fin D → Fin M) i => f (x i)
  Wins f images x := ∃ i, f x = images i

/-- Given `D` independent uniform targets, point to one that the algorithm `earlier` has received as an answer. The function is
drawn from `μ`. -/
def selectionGame {N M : ℕ} [NeZero N] (μ : Law (Fin M → Fin N)) (earlier : QueryAlg (Fin M) (Fin N) Unit) (D : ℕ) :
    Game (Fin M → Fin N) (Fin M) (Fin N) (Fin D → Fin N) (Fin D) where
  table := μ
  oracle f := f
  challenge _ := unif _
  Wins f targets d := ∃ x ∈ earlier.asked f, f x = targets d

/-! ## Parameters -/

/-- The paper's standing assumptions. The last parameter is the number of blocks or the number of targets. -/
structure Admissible (N S T B : ℕ) : Prop where
  sixteen_le : 16 ≤ N
  advice_pos : 1 ≤ S
  blocks_pos : 1 ≤ B
  blocks_le : B ≤ T

/-- The logarithm to base two. -/
abbrev lg (x : ℝ) : ℝ := Real.logb 2 x

/-- The success probability that the STB conjecture predicts. -/
def stb (N S T B : ℕ) : ℝ := (S * T * B + T ^ 2) / N

/-- The same for a sponge with `R` outer and `N` inner values. -/
def spongeStb (R N S T B : ℕ) : ℝ := S * T * B / N + T ^ 2 / min (N : ℝ) R

end ShortCollisions
