import Shared.Cryptography.Definitions.LocalFunctions
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Sparse LPN and Goldreich's function: the notions of Section 3

The key has `n` bits. A sample is a tuple of `k` positions and a label, which is a predicate of the key at those
positions. The shared library provides the hypergraphs `Tuples`, Goldreich's function `localFunction`, the predicate
`noisyXor η` of sparse LPN, the joint law `plantedLocal` of the samples and a uniform key, and the usual notions of
circuits, polynomial time, one-wayness and pseudorandomness.

`∀ᶠ n in atTop, ∀ [NeZero n]` means "for all large `n`". The second part only says that `n ≠ 0`, so that a position can
be drawn.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset

variable {n m k : ℕ} {σ : ℝ}

/-! ## Samples -/

/-- A tuple of `k` positions in a key of `n` bits. -/
abbrev Tuple (n k : ℕ) : Type := Fin k → Fin n

/-- What an attacker sees: a hypergraph of `m` tuples, and their labels. -/
abbrev Samples (n m k : ℕ) : Type := Tuples n m k × Str m

/-- A randomized predicate gives the law of the label for each value of `k` bits. -/
abbrev Predicate (k : ℕ) : Type := Str k → Law F2

/-- An ordinary function, regarded as a randomized one. -/
def deterministic {X Y : Type} (f : X → Y) (x : X) : Law Y := .pure (f x)

/-- The samples for a uniform key, on a hypergraph drawn from `A`. -/
def planted (A : Law (Tuples n m k)) (P : Predicate k) : Law (Samples n m k) := (plantedLocal A P).map Prod.fst

/-- The two models. Either the positions within a tuple are distinct, or they may repeat. -/
inductive Positions
  | distinct
  | repetitions

/-- A random hypergraph consists of `m` independent uniform tuples of the model. -/
def Positions.hypergraph (model : Positions) (n m k : ℕ) [NeZero n] : Law (Tuples n m k) :=
  match model with
  | distinct => distinctTuples n m k
  | repetitions => unif (Tuples n m k)

/-- The number `n ^ σ`, rounded down. -/
def power (n : ℕ) (σ : ℝ) : ℕ := ⌊(n : ℝ) ^ σ⌋₊

/-- A law of hypergraphs with `n ^ σ` tuples, for each length `n ≠ 0` of the key. -/
def Ensemble (k : ℕ) (σ : ℝ) : Type := ∀ (n : ℕ) [NeZero n], Law (Tuples n (power n σ) k)

/-- The random hypergraphs with `n ^ σ` tuples. Positions are distinct unless the other model is named. -/
def hypergraphs (k : ℕ) (σ : ℝ) (model : Positions := .distinct) : Ensemble k σ :=
  fun n _ => model.hypergraph n (power n σ) k

/-! ## Resilience, covers and girth -/

/-- The predicate is 1 on half of its inputs. -/
def Balanced (P : Str k → F2) : Prop := ((unif (Str k)).pr fun z => P z = 1) = 1 / 2

/-- The predicate is balanced, and remains balanced whenever at most `r` of its inputs are fixed. -/
def Resilient (r : ℕ) (P : Str k → F2) : Prop :=
  ∀ (I : Finset (Fin k)) (fixed : Str k), #I ≤ r → Balanced fun z => P (I.piecewise fixed z)

/-- The tuples `A i` with `i ∈ I` form a `t`-cover: one can mark at least `t` entries of each, so that every position is
marked an even number of times. -/
def IsCover {ι : Type} (t : ℕ) (A : ι → Tuple n k) (I : Finset ι) : Prop :=
  I.Nonempty ∧ ∃ marked : ι → Finset (Fin k),
    (∀ i ∈ I, t ≤ #(marked i)) ∧ ∀ v : Fin n, Even (∑ i ∈ I, #{e ∈ marked i | A i e = v})

/-- The `t`-girth of `A` is greater than `w`. -/
def GirthAbove {ι : Type} (t w : ℕ) (A : ι → Tuple n k) : Prop := ∀ I : Finset ι, IsCover t A I → w < #I

/-- The hypergraphs of `A`, conditioned to have `t`-girth greater than `w n`. In the theorems almost all of them do
(`GirthIsLarge`, and `girth_above_constant` in `Main` for a constant `w`). -/
def Ensemble.givenGirth (A : Ensemble k σ) (t : ℕ) (w : ℕ → ℕ) : Ensemble k σ :=
  fun n _ => (A n).cond (GirthAbove t (w n))

/-- The bounds on the girth that the theorems allow: `w` tends to infinity, and is at most `n ^ δ` for a constant
`δ < (t - 2σ) / (t - 2)`. -/
def GirthBound (t : ℕ) (σ : ℝ) (w : ℕ → ℕ) : Prop :=
  Tendsto w atTop atTop ∧ ∃ δ : ℝ, δ < (t - 2 * σ) / (t - 2) ∧ ∀ᶠ n : ℕ in atTop, w n ≤ (n : ℝ) ^ δ

/-! ## The search problems -/

/-- The string `y` is the key `x` of `k`-sparse LPN. For even `k` the complement counts too, since it gives the same
samples. -/
def IsKey (k : ℕ) (x y : Str n) : Prop := y = x ∨ Even k ∧ y = x + 1

/-- The probability that `solver` recovers a uniform key from samples of sparse LPN with noise rate `η`. -/
def recoveryProb (A : Law (Tuples n m k)) (η : ℝ) (solver : Samples n m k → Law (Str n)) : ℝ :=
  (plantedLocal A (noisyXor η)).ex fun (seen, x) => (solver seen).pr (IsKey k x)

/-- No circuit of size `S` recovers the key with probability above `ε`. -/
def KeyHidden (A : Law (Tuples n m k)) (η : ℝ) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ solver : Samples n m k → Str n, HasCirc solver S → recoveryProb A η (deterministic solver) ≤ ε

/-- The search problem for sparse LPN is hard for circuits of size `S n`: for all large `n`, they recover the key with
probability at most 1/2. -/
def SearchHardFor (A : Ensemble k σ) (η : ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ [NeZero n], KeyHidden (A n) (η n) (S n) (1 / 2)

/-- The search problem is hard for circuits of every polynomial size. -/
def SearchHard (A : Ensemble k σ) (η : ℕ → ℝ) : Prop := ∀ c : ℕ, SearchHardFor A η (· ^ c)

/-- The search problem is hard for algorithms that run in probabilistic polynomial time. -/
def UniformlySearchHard (A : Ensemble k σ) (η : ℕ → ℝ) : Prop :=
  ∀ solver : ∀ n, Samples n (power n σ) k → Law (Str n), PPT solver →
    ∀ᶠ n in atTop, ∀ [NeZero n], recoveryProb (A n) (η n) (solver n) ≤ 1 / 2

/-- Goldreich's function is one-way for circuits of size `S n`: for all large `n`, they find a preimage with probability
at most 1/2. -/
def OneWayFor (A : Ensemble k σ) (P : Str k → F2) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ [NeZero n], OneWayFamily (A n) (localFunction P) (S n) (1 / 2)

/-- Goldreich's function is one-way for circuits of every polynomial size. This is a form of weak one-wayness, which
makes the theorems that assume it stronger. -/
def IsOneWay (A : Ensemble k σ) (P : Str k → F2) : Prop := ∀ c : ℕ, OneWayFor A P (· ^ c)

/-! ## The decision problem -/

/-- The advantage of `D` in telling the labels from uniform bits, given the hypergraph. The shared notion
`PseudorandomGiven (planted A P) S ε` says that this is at most `ε` for every circuit of size `S`. -/
def labelAdvantage (A : Law (Tuples n m k)) (P : Predicate k) (D : Samples n m k → Law F2) : ℝ :=
  advantage D (planted A P) (A.prod (unif (Str m)))

/-- The labels look uniform to circuits that are given the hypergraph. The level `WithAdvantage ε` says that circuits of
polynomial size have advantage at most `ε n`, and `Polynomially` that they have negligible advantage. The level
`AtSize S` says that circuits of size `S n` have advantage at most `1 / S n`. All of them speak of all large `n`. -/
def LooksRandom (A : Ensemble k σ) (P : ℕ → Predicate k) (level : Level) : Prop :=
  level fun n S ε => ∀ [NeZero n], PseudorandomGiven (planted (A n) (P n)) S ε

/-- Every distinguisher that runs in probabilistic polynomial time has advantage at most `ε n`, for all large `n`. -/
def UniformlyLooksRandom (A : Ensemble k σ) (P : ℕ → Predicate k) (ε : ℕ → ℝ) : Prop :=
  ∀ D : ∀ n, Samples n (power n σ) k → Law F2, PPT D →
    ∀ᶠ n in atTop, ∀ [NeZero n], labelAdvantage (A n) (P n) (D n) ≤ ε n

/-! ## The distinguisher that compares two labels -/

/-- The two tuples agree in the entries indexed by `I`, and share no other position. If `I` consists of all entries,
then twins are a repeated tuple. -/
def Twins (I : Finset (Fin k)) (a a' : Tuple n k) : Prop := ∀ e e', a e = a' e' ↔ e = e' ∧ e ∈ I

open Classical in
/-- The first pair of twins in the hypergraph, if there is one. -/
def firstTwins (I : Finset (Fin k)) (A : Tuples n m k) : Option (Fin m × Fin m) :=
  (allOf (Fin m × Fin m)).find? fun p => p.1 ≠ p.2 ∧ Twins I (A p.1) (A p.2)

/-- The sum of the labels of the first pair of twins, or 0 if there is none. -/
def compareTwins (I : Finset (Fin k)) (seen : Samples n m k) : F2 :=
  (firstTwins I seen.1).elim 0 fun p => seen.2 p.1 + seen.2 p.2

end SparseSearchToDecision
