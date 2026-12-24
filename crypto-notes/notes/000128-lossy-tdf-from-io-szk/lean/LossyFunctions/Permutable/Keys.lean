import LossyFunctions.Background
import LossyFunctions.Permutable.Dealing
import Shared.Complexity.Math.Counting
import Shared.Cryptography.Pseudorandom.AnyTests

/-!
# The construction, after Shmueli and Zhandry

The key gives coins to each interval of each round, through trees of Goldreich, Goldwasser and Micali. The coins choose
the height at the midpoint.

A permuted key omits the trees of the round that parts the two neighbors. In their place it has the trees punctured at
the intervals beside them, and the heights at those intervals written out. Two intervals of each length are punctured.
We use one tree for each length and each parity of an interval, so that every tree is punctured once.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Complexity Cryptography

/-- The permutation that merges single cards into ever larger piles. -/
def shuffle {m : ℕ} (R : ℕ → ℕ → ℕ) (x : Str m) : Str m := ofNumber m (source m R (number x) m)

/-- Its inverse, which deals them out. -/
def unshuffle {m : ℕ} (R : ℕ → ℕ → ℕ) (y : Str m) : Str m := ofNumber m (place m R (number y) m)

variable (S : MidpointSampler) {k : ℕ} (G : Str k → Str k × Str k)

/-- Many seeds from one. -/
def seeds (l : ℕ) (seed : Str k) : Fin l → Str k := (copath G (fun _ => 0) seed).1

/-- Many bits from one seed. -/
def stretch (l : ℕ) (seed : Str k) : Str l := fun t => orZero (seeds G l seed t) 0

/-- The roots of the trees of all the rounds. -/
abbrev Forest (k : ℕ) : Type := Fin k → Fin (2 * k) → Str k

/-- The key is stretched to all of them. -/
def forest (key : Str k) : Forest k := fun j t => seeds G (k * (2 * k)) key (finProdFinEquiv (j, t))

/-- The rule that draws each midpoint with the seed at a leaf of a tree. The tree `2 * i + u % 2` serves the interval
`u` of length `2 ^ (i + 1)`. Intervals from `2 ^ k` on hold no cards. -/
def ruleOf (leaf : (tree : ℕ) → Str k → Str k) : Rule := fun i u a b =>
  S.draw k (2 ^ i) a b (stretch G _ (if u < 2 ^ k then leaf (2 * i + u % 2) (bin k u) else 0))

/-- The rule of a round, from the roots of its trees. -/
def rule (roots : Fin (2 * k) → Str k) : Rule := ruleOf S G fun t x => ggm G (orZero roots t) (List.ofFn x)

/-- **The merges of a key.** -/
def merges (m : ℕ) (rounds : Forest k) (j : ℕ) : ℕ → ℕ :=
  (rule S G (orZero rounds j)).merge (m - 1 - j)

/-! ## Permuted keys -/

/-- The interval beside `y` that the tree `t` serves. -/
def hole (y t : ℕ) : ℕ := y / 2 ^ (t / 2 + 1) + (y / 2 ^ (t / 2 + 1) + t) % 2

/-- The path, with its steps `y` and `y + 1` exchanged if `c` is set. -/
def reflectIf (c : Bool) (y : ℕ) (R : ℕ → ℕ) (z : ℕ) : ℕ := if c then reflect y R z else R z

/-- The heights of a path at the midpoints of the intervals beside `y`. -/
def heights (k y : ℕ) (R : ℕ → ℕ) : Fin (2 * k) → Str (k + 2) := fun t => bin (k + 2) (R (center (t / 2) (hole y t)))

/-- Punctured trees, and the heights that replace their missing leaves. -/
abbrev PuncturedRound (k : ℕ) : Type := (Fin (2 * k) → PuncturedKey 1 k (Str k)) × (Fin (2 * k) → Str (k + 2))

/-- A round with piles of `2 ^ h` cards, punctured beside `y`. Only the heights depend on `c`. -/
def punctureRound (c : Bool) (h y : ℕ) (roots : Fin (2 * k) → Str k) : PuncturedRound k :=
  (fun t => ggmPuncture G (roots t) fun _ => bin k (hole y t), heights k y (reflectIf c y ((rule S G roots).merge h)))

/-- Read the height if it is written out, and otherwise draw it as before. -/
def puncturedRule (y : ℕ) (key : PuncturedRound k) : Rule := fun i u a b =>
  if Beside y i u then num (orZero key.2 (2 * i + u % 2))
  else ruleOf S G (fun t => ggmPunctured G (orZero key.1 t)) i u a b

/-- The trees of all rounds but one, the number of that round, the place of the two neighbors in it, and that round
punctured. -/
abbrev PermutedKey (k : ℕ) : Type := Forest k × Str k × Str k × PuncturedRound k

/-- The key punctured in the round `j`, at the place of the card `y`. -/
def punctureAt (m : ℕ) (c : Bool) (y j : ℕ) (rounds : Forest k) : PermutedKey k :=
  (fun t => if t.val = j then 0 else rounds t, bin k j, bin k (place m (merges S G m rounds) y j),
    punctureRound S G c (m - 1 - j) (place m (merges S G m rounds) y j) (orZero rounds j))

/-- **The permuted key** for the outputs `y` and `y + 1`. -/
def permutedKey (m : ℕ) (c : Bool) (y : ℕ) (rounds : Forest k) : PermutedKey k :=
  punctureAt S G m c y (parting m (merges S G m rounds) y) rounds

/-- The merges of a permuted key. -/
def permutedMerges (m : ℕ) (key : PermutedKey k) (j z : ℕ) : ℕ :=
  if j = num key.2.1 then (puncturedRule S G (num key.2.2.1) key.2.2.2).merge (m - 1 - j) z else merges S G m key.1 j z

end LossyFunctions.Permutable
