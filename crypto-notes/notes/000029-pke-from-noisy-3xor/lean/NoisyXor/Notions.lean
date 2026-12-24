import NoisyXor.Definitions
import Shared.Cryptography.ExtraGates.Definitions

/-! # The stations of the proof

    hard predicate → parities → noisy generator → noisy lookup matrices → pads and a shallow cipher
                         └────→ circular security

This file defines the objects in this picture, and what an arrow means. From here on an attacker is a circuit that may use
an arbitrary set `G` of extra gates. The empty set gives classical circuits, and a well chosen set stands in for quantum
circuits, so one proof serves for both. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter

/-- An arrow between two claims about a scale `z` and a level `L`, that is, about objects of size `2 ^ O(z)` and attackers of
size `2 ^ L`. The first claim, at scales of at least `Ω(z)` and levels `O(L + z)`, gives the second. -/
def Gives (A B : ℕ → ℕ → Prop) : Prop :=
  ∃ F > 0, ∀ᶠ z in atTop, ∀ L ≤ 2 ^ (z / F), (∀ v ≥ z / F, ∀ L' ≤ F * (L + z), A v L') → B z L

variable (G : GateSet) {k : ℕ}

/-- Draw a public value, and then an output that depends on it. -/
def joint {X Y : Type} (pub : Law X) (out : X → Law Y) : Law (X × Y) := pub.bind fun x => (out x).map (x, ·)

/-- The output looks uniform to attackers who also see the public value. -/
def LooksUniformGiven {X Y : Type} [Bits X] [Bits Y] [Finite Y] [Nonempty Y] (s : ℕ) (ε : ℝ) (pub : Law X)
    (out : X → Law Y) : Prop :=
  joint pub out ≈[G; s, ε] pub.prod (unif Y)

/-! ## Samples of a predicate (Definition 9.1) -/

/-- The law of one tuple. -/
def Positions.tuple (k : ℕ) (X : Type) [Finite X] [Nonempty X] : Positions → Law (Fin k → X)
  | any => unif _
  | distinct => (unif _).cond Function.Injective

section
variable {X : Type} (tuple : Law (Fin k → X)) (P : Predicate k)

/-- A tuple and its output under the key `x`. -/
def sample (x : X → F2) : Law ((Fin k → X) × F2) := joint tuple fun a => P (x ∘ a)

variable [Bits X] [Finite X] (m s : ℕ)

/-- The paper's KR: from `m` samples, circuits of size `s` recover the key with probability at most `p`. -/
def KeyHiddenWith (p : ℝ) : Prop := ∀ A : (Fin m → (Fin k → X) × F2) → X → F2, HasCircWith G A s →
  ((unif (X → F2)).ex fun x => ((sample tuple P x).iid (Fin m)).pr fun seen => SameKey P (A seen) x) ≤ p

/-- The paper's DI: circuits of size `s` tell the outputs from independent bits of the law `ν` with advantage at most `ε`. -/
def LooksIndependentWith (ν : Law F2) (ε : ℝ) : Prop :=
  ((unif (X → F2)).bind fun x => (sample tuple P x).iid (Fin m)) ≈[G; s, ε] (tuple.prod ν).iid (Fin m)

/-- One of the two holds, with the bound `1 - η`. -/
def HardWith (η : ℝ) : Prop := KeyHiddenWith G tuple P m s (1 - η) ∨ ∃ ν, LooksIndependentWith G tuple P m s ν (1 - η)

end

/-- The assumption of Theorem 5.1 for keys of `2 ^ u` bits and attackers of size `2 ^ L`. -/
def HardPredicate (model : Positions) (P : Predicate k) (d u L : ℕ) : Prop :=
  HardWith G (model.tuple k (Fin (2 ^ u))) P (stretch d u) (2 ^ L) (tiny k d u)

/-! ## Parities and generators -/

/-- The paper's PA, with `κ` blocks of `n = 2 ^ u` bits, `n ^ (1 + 1 / d)` samples and the advantage `1 / n`. -/
def HardParities (κ : ℕ) (μ : ℝ) (d u L : ℕ) : Prop :=
  paritySamples (Fin κ) μ u (stretch d u) ≈[G; 2 ^ L, 1 / 2 ^ u] unif _

/-- There is a noisy local generator from `n = 2 ^ v` to `n ^ (1 + 1 / d)` bits with advantage `1 / (e v)` (Definition
5.4). -/
def NoisyGenerator (k : ℕ) (μ : ℝ) (d e v L : ℕ) : Prop :=
  ∃ F : Law (LocalMap k (Fin (2 ^ v)) (Fin (stretch d v))), LooksUniformGiven G (2 ^ L) (1 / (e * v)) F (noisyOutputs μ)

/-! ## Noisy lookup matrices (Definition 6.3) -/

/-- A matrix whose rows have independent keys and share a public string, and whose columns are the addresses of `N` bits.
The public string gives each address `ν` lists of `K` pointers of `l` bits. An entry is meant to be a sum of `ν * 2 ^ H`
products, each of `K` lookups in the tables of its row. -/
structure NoisyMatrix (N l K ν H : ℕ) where
  (Public Key : Type)
  pub : Law Public
  key : Law Key
  pointer : Public → Str N → Fin ν → Fin K → Str l
  table : Key → Fin ν → Fin (2 ^ H) → Fin K → Str l → F2
  /-- The paper's `θ`: the tosses. -/
  entry : Public → Key → Str N → F2

namespace NoisyMatrix
variable {N l K ν H : ℕ}

/-- The paper's `θ̂`: the entry that the favorites would give. -/
def ideal (M : NoisyMatrix N l K ν H) (w : M.Public) (key : M.Key) (α : Str N) : F2 :=
  ∑ m, ∑ ι, ∏ a, M.table key m ι a (M.pointer w α m a)

/-- The matrix has security level `L` and error `δ`. -/
structure Secure (M : NoisyMatrix N l K ν H) (L : ℕ) (δ : ℝ) : Prop where
  /-- Up to `2 ^ L` rows look uniform to attackers who see all pointers. -/
  pseudorandom (Row : Type) [Fintype Row] (few : Fintype.card Row ≤ 2 ^ L) :
    (M.pub.bind fun w => (M.key.iid Row).map fun key => (M.pointer w, fun r => M.entry w (key r)))
      ≈[G; 2 ^ L, 1 / 2 ^ L] (M.pub.map M.pointer).prod (unif (Row → Str N → F2))
  rare_error (w α) : (M.key.pr fun key => M.entry w key α ≠ M.ideal w key α) ≤ δ

end NoisyMatrix

/-- The conclusion of Lemma 6.4, for all lengths between `z` and `U z`. Addresses that are `2 ^ e` times as long as the
pointers take `K = 2 ^ O(e)` lookups, and the error `2 ^ -q` takes words of `O(q)` bits. -/
def NoisyMatrices (x U z L : ℕ) : Prop :=
  ∀ e l N q, 2 ^ e ≤ U → z ≤ l → l ≤ N → N ≤ 2 ^ e * l → N ≤ U * z → 0 < q → q ≤ U * z →
    let K := 2 ^ (x * (e + 1))
    let ν := 2 * L + N + 3
    ∃ M : NoisyMatrix N l K ν (K * q), M.Secure G L ((ν * K : ℕ) / 2 ^ q)

end NoisyXor
