import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.Netlist
import Shared.Cryptography.Definitions.LocalFunctions
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Definitions

The first half of this file has the notions of Section 3 of the paper. The second half has the predicate and the reuse
maps of Section 4. The following come from the shared library.

* `Str n` is the type of `n`-bit strings. `[NeZero n]` says that `n ≠ 0`.
* A `Law` is a probability distribution. `unif` is the uniform one, `law f` is that of `f` on a uniform argument, and
  `μ.bind f` draws `a` from `μ` and then draws from `f a`. `bernoulliBits ι η` draws independent bits that are 1 with
  probability `η`, and `examples q f` draws `q` uniform strings, each with its value under `f`. `μ.pr` is the
  probability of an event, and `μ.ex` the expectation of a function.
* `distinctTuples n m k` draws `m` uniform tuples of `k` distinct positions below `n`, and `localFunction P G x` applies
  `P` to the bits of `x` at each tuple of `G`.
* `HasCirc f S` says that a circuit of `S` gates computes `f`. `advantage D μ ν` is the advantage of the test `D`.
* `μ ≈[S, ε] ν` says that circuits of `S` gates have advantage at most `ε`. `WithAdvantage ε` asks for the bound `ε n`
  at every polynomial size and all large `n`, and `Indistinguishable` asks for a negligible bound.
* `PPT` and `Samplable` say that one Turing machine with fair coins draws from a distribution in polynomial time.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Filter Finset

variable {n k K : ℕ}

/-! ## Sparse LPN and Goldreich's generator -/

/-- `m` samples: their tuples, each of `k` positions in a key of `n` bits, and their labels. -/
abbrev Samples (n m k : ℕ) : Type := Tuples n m k × Str m

/-- The XOR of `k` bits. -/
def parity (k : ℕ) (z : Str k) : F2 := ∑ j, z j

/-- `m` samples of `k`-sparse LPN with the key `x` and the noise rate `η`. -/
def lpnSamples [NeZero n] (k m : ℕ) (η : ℝ) (x : Str n) : Law (Samples n m k) := do
  let G ← distinctTuples n m k
  let e ← bernoulliBits (Fin m) η
  return (G, localFunction (parity k) G x + e)

/-- A uniformly random hypergraph, and the `m` outputs of Goldreich's generator on the key `x`. -/
def goldreichSamples [NeZero n] (P : Str K → F2) (m : ℕ) (x : Str n) : Law (Samples n m K) := do
  let G ← distinctTuples n m K
  return (G, localFunction P G x)

/-- `m` samples with uniformly random labels. -/
def uniformSamples (n m k : ℕ) [NeZero n] : Law (Samples n m k) := (distinctTuples n m k).prod (unif (Str m))

/-- Decisional `k`-sparse LPN with `m n` samples and the noise rate `η n` is `ε`-hard. -/
def SparseLpnHard (k : ℕ) (m : ℕ → ℕ) (η ε : ℕ → ℝ) : Prop :=
  WithAdvantage ε fun n size bound => ∀ [NeZero n],
    (unif (Str n)).bind (lpnSamples k (m n) (η n)) ≈[size, bound] uniformSamples n (m n) k

/-- Its key is hard to find: circuits of polynomial size succeed with probability at most 1/2. For even `k` the
complement `x + 1` of the key gives the same samples, so finding it counts as a success. -/
def SparseLpnSearchHard (k : ℕ) (m : ℕ → ℕ) (η : ℕ → ℝ) : Prop :=
  WithAdvantage (fun _ => 1 / 2) fun n size bound => ∀ [NeZero n] (A : Samples n (m n) k → Str n), HasCirc A size →
    ((unif (Str n)).ex fun x => (lpnSamples k (m n) (η n) x).pr fun w => A w = x ∨ Even k ∧ A w = x + 1) ≤ bound

/-- Goldreich's generator with the predicate `P` and `m n` outputs is `ε`-pseudorandom. -/
def GoldreichPseudorandom (P : Str K → F2) (m : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  WithAdvantage ε fun n size bound => ∀ [NeZero n],
    (unif (Str n)).bind (goldreichSamples P (m n)) ≈[size, bound] uniformSamples n (m n) K

/-- `P` is 1 on exactly half of all strings. -/
def Balanced (P : Str K → F2) : Prop := (unif (Str K)).pr (P · = 1) = 1 / 2

/-! ## Local generators with negligible advantage -/

/-- Some collection of local generators from `n` bits to `m n` bits leaves circuits of polynomial size a negligible
advantage. We ask for a collection of a special form. Its public parameter is a hypergraph, which a polynomial-time
machine draws from fair coins, and each output applies one fixed predicate to `d` bits of the uniform seed. The machine
has to write down `m n` tuples, so `m` is at most polynomial. -/
def LocalGeneratorExists (m : ℕ → ℕ) : Prop :=
  ∃ (d : ℕ) (Q : Str d → F2) (hypergraph : ∀ n, Law (Tuples n (m n) d)), Samplable hypergraph ∧
    Indistinguishable (fun n => (hypergraph n).bind fun G => law fun seed : Str n => (G, localFunction Q G seed))
      fun n => (hypergraph n).prod (unif (Str (m n)))

/-! ## Learning -/

/-- The functions with AC⁰ circuits of depth 3 and size `n²`, whether the size counts gates or wires. The gates are ANDs
and ORs, and the inputs are the literals: `(i, b)` says that the `i`-th variable is `b`. -/
def depthThree (n : ℕ) : Set (Str n → F2) :=
  {f | ∃ C : Circuit (Fin n × F2) Unit, C.Over (fun g => ∃ k, g = .and k ∨ g = .or k) ∧ C.DepthAtMost 3 ∧
    C.size ≤ n ^ 2 ∧ C.wires ≤ n ^ 2 ∧ ∀ z, f z = 1 ↔ C.eval (fun literal => z literal.1 = literal.2) ()}

/-- The class can be learned in polynomial time from uniform examples. The learner may output any circuit. It has to
reach only the accuracy 3/4, with probability 3/4, and only for large `n`, so every PAC learner is a learner in this
sense. -/
def Learnable (functions : ∀ n, Set (Str n → F2)) : Prop :=
  ∃ (d : ℕ) (learner : ∀ n, (Fin (n ^ d) → Str n × F2) → Law (Netlist (Fin n) Unit)), PPT learner ∧
    ∀ᶠ n in atTop, ∀ f ∈ functions n,
      3 / 4 ≤ ((examples (n ^ d) f).bind (learner n)).pr fun H => 3 / 4 ≤ (unif (Str n)).pr fun z => H.run z () = f z

/-! ## The predicate -/

/-- `f` applied to copies of `g` on consecutive groups of bits. Here `finProdFinEquiv (i, j)` is `j + b * i`. -/
def compose {a b : ℕ} (f : Str a → F2) (g : Str b → F2) (z : Str (a * b)) : F2 :=
  f fun i => g fun j => z (finProdFinEquiv (i, j))

/-- Ambainis's function tells whether four bits are sorted, in either direction. -/
def sort (z : Str 4) : F2 := if Monotone (fun i => (z i).val) ∨ Antitone (fun i => (z i).val) then 1 else 0

/-- Ambainis's function, composed with itself in a tree of height `h`. -/
def sortTree : ∀ h, Str (4 ^ h) → F2
  | 0, z => z ⟨0, one_pos⟩
  | h + 1, z => compose sort (sortTree h) fun i => z (i.cast (pow_succ' 4 h).symm)

/-- The majority of `T` bits. -/
def maj (T : ℕ) (y : Str T) : F2 := if T < 2 * #{i | y i = 1} then 1 else 0

/-- The paper's `g_{h,T}`: a majority vote among `T` copies of the tree. -/
def vote (h T : ℕ) : Str (T * 4 ^ h) → F2 := compose (maj T) (sortTree h)

/-- The height `h` of equation (4.2), for equations with `k` terms and for `r` errors. -/
def height (k r : ℕ) : ℕ := sInf {h | 6 * r * k * (2 ^ h * (h + 1) ^ Nat.log 2 r) ≤ 3 ^ h}

/-- The number `T` of copies in equation (4.2). -/
def voters (k r : ℕ) : ℕ := 4 * r * sInf {p | p.Prime ∧ 3 ^ height k r ≤ p} + 2 * r - 1

/-- The arity `K` of the predicate. -/
def arity (k r : ℕ) : ℕ := voters k r * 4 ^ height k r * (k * (k - 1))

/-- **The predicate** takes the parities of groups of `k (k - 1)` bits, and puts them to the vote. -/
def predicate (k r : ℕ) : Str (arity k r) → F2 := compose (vote (height k r) (voters k r)) (parity (k * (k - 1)))

/-! ## Reuse maps (Definition 4.1) -/

/-- A reuse map on `t` coordinates. A coordinate `u` that reuses nothing is read as a sum of `s` samples, where
`s = k - 1`. If `reuses v = some (u, j)`, then the coordinate `v` reuses the `j`-th of these samples. -/
structure ReuseMap (t s : ℕ) where
  reuses : Fin t → Option (Fin t × Fin s)
  reuses_eq_none : ∀ {v u j}, reuses v = some (u, j) → reuses u = none

variable {t s : ℕ}

/-- An error pattern marks the coordinates that one wrong sample flips. A sample of `u` flips `u` and all the
coordinates that reuse this sample. A new sample, drawn for a coordinate `v` that reuses another, flips only `v`. -/
inductive ReuseMap.IsPattern (φ : ReuseMap t s) : Str t → Prop
  | own (u : Fin t) (j : Fin s) : φ.reuses u = none →
      φ.IsPattern (Pi.single u 1 + fun v => if φ.reuses v = some (u, j) then 1 else 0)
  | new (v : Fin t) : φ.reuses v ≠ none → φ.IsPattern (Pi.single v 1)

/-- `φ` tolerates `r` errors for `g` at `c`: no sum of at most `r` error patterns changes the value of `g`. -/
def ReuseMap.Tolerates (φ : ReuseMap t s) (r : ℕ) (g : Str t → F2) (c : Str t) : Prop :=
  ∀ errors : List (Str t), errors.length ≤ r → (∀ w ∈ errors, φ.IsPattern w) → g (c + errors.sum) = g c

end GoldreichFromLpn
