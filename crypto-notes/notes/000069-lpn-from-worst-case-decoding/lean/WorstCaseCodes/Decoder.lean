import Shared.Probability.MarkovChain
import WorstCaseCodes.Background.RandomBits
import WorstCaseCodes.Definitions

/-!
# The decoder

The algorithm of Section 3, as a distribution that depends on the solver. `Reduction/` proves that it decodes, and `Cost/`
that it runs in polynomial time. Here `μ + ν` is the sum of independent samples, and `t • μ` the sum of `t` samples of `μ`.

The paper's decoder works out which extra noise, equation, position and layers a failure points at, and when to stop
practicing. This one simply tries them all. It can recognize a partial detector by sampling, and it can recognize the error,
which is the lightest word of its coset. All signs `±1` are written as bits, so a product of signs is a sum of bits.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset Matrix

/-! ## Parameters (Section 3.1) -/

/-- Few positions will lie in more than `r` of the weak spots of a detector. The top level is `h`. -/
def r (h : ℕ) : ℕ := 5 * h ^ 2

/-- A detector is the majority of `K` partial detectors. -/
def K (h : ℕ) : ℕ := 4 * r h * (h + 1) + 1

/-- A detector of level `l` errs with probability at most `B ωˡ`. -/
def B (h : ℕ) : ℕ := 52 * K h

/-- The decoder's noise rates are multiples of `1 / grid`, so that fair coins give them exactly. -/
def grid (n m T : ℕ) : ℕ := 2 ^ Nat.clog 2 (8 * m * T * n ^ 2)

/-- What one attempt at decoding starts from. -/
structure Params (h : ℕ) where
  /-- The length of the code. -/
  n : ℕ
  /-- The solver's number of unknowns. -/
  k : ℕ
  /-- The solver's number of equations. -/
  m : ℕ
  /-- The solver succeeds with probability `ε = 1 / T`. -/
  T : ℕ
  /-- The errors have the rate `η = rate / grid`. -/
  rate : ℕ
  /-- The paper's `1 / θ`. -/
  b : ℕ
  /-- The rows span the code. -/
  G : Matrix (Fin k) (Fin n) F2
  /-- If the code has dimension below `k`, the columns span the coefficients that are missing from the range of `G`. -/
  pad : Matrix (Fin k) (Fin k) F2

namespace Params
variable {h : ℕ} (P : Params h)

/-- The paper's `1 / ω`. -/
def N : ℕ := P.b ^ (2 * h)

/-- The paper's `1 / α`. -/
def A : ℕ := 4 * P.m * P.n * P.T

def Λ : ℕ := Nat.log 2 P.A + 1

/-- The number of layers in the sums that the decoder starts with. -/
def J : ℕ := 4 * P.Λ * P.N

/-- The number of layers at a position that a detector of level `l` has cleared. -/
def layers (l : Fin (h + 1)) : ℕ := P.J * P.N ^ l.val

/-- The noise rate with the numerator `ζ`. -/
def rateOf (ζ : ℕ) : ℝ := ζ / grid P.n P.m P.T

def η : ℝ := P.rateOf P.rate

/-- The distribution of the error, and of each layer. -/
def noise : Law (Str P.n) := bernoulliBits (Fin P.n) P.η

/-! ## Sums and trials (Section 3.3) -/

/-- How far each position is trusted to be free of error. -/
abbrev Trust : Type := Fin P.n → Fin (h + 1)

/-- The numerators of the rates of extra noise. -/
abbrev Extra : Type := Fin (grid P.n P.m P.T + 1)

/-- One equation: its coefficients and its right side. -/
abbrev Row : Type := Str P.k × F2

/-- Whether a position with the trust `l` joins a sum, not counting `omitted` of its layers. -/
def coordinate (l : Fin (h + 1)) (omitted : ℕ) : Law F2 :=
  if l = Fin.last h then unif F2 else (P.layers l - omitted) • bernoulliBit P.η

/-- The random set `v` of positions whose equations are added up (3.5). -/
def sums (trust : P.Trust) : Law (Str P.n) := Law.pi fun i => P.coordinate (trust i) 0

/-- The sum over `v` of the equations in the word `x` (2.1). -/
def sumOf (x v : Str P.n) : P.Row := (P.G *ᵥ v, v ⬝ᵥ x)

/-- What is added to each sum: uniform coefficients for the unknowns that the code does not use, and extra noise. -/
def filler (ζ : P.Extra) : Law P.Row := (law fun u : Str P.k => P.pad *ᵥ u).prod (bernoulliBit (P.rateOf ζ))

/-- A random equation for the solver. -/
def equation (x : Str P.n) (trust : P.Trust) (ζ : P.Extra) : Law P.Row := (P.sums trust).map (P.sumOf x) + P.filler ζ

/-- Draw independent equations, shift their solution by a uniform vector, call the solver, and shift its answer back. -/
def solve (solver : Solver P.k P.m) (equations : Fin P.m → Law P.Row) : Law (Str P.k) :=
  (Law.pi equations).bind fun rows => (unif (Str P.k)).bind fun shift =>
    (solver (of fun j => (rows j).1, fun j => (rows j).1 ⬝ᵥ shift + (rows j).2)).map (· + shift)

/-- Construction 3.6: a guess at the error in `x`. -/
def trial (solver : Solver P.k P.m) (x : Str P.n) (trust : P.Trust) (ζ : P.Extra) : Law (Str P.n) :=
  (P.solve solver fun _ => P.equation x trust ζ).map fun s => x + s ᵥ* P.G

/-- Let the positions in `U` join the sums with probability 1/2. -/
def raise (trust : P.Trust) (U : Finset (Fin P.n)) : P.Trust := fun i => if i ∈ U then Fin.last h else trust i

/-! ## How much the decoder practices -/

/-- What a failure may point at: the extra noise, an equation `j`, a position `i`, and numbers of layers `p` and `q`. -/
abbrev Choice : Type := P.Extra × Fin P.m × Fin P.n × Fin P.J × Fin (P.layers (Fin.last h))

/-- At most `n h K` rounds can make progress, and the decoder has `n` times as many. -/
def rounds : ℕ := P.n * (P.n * (h * K h))

/-- Means are estimated to within `1 / precision`. -/
def precision : ℕ := 16 * P.A ^ 2 * P.N ^ h

/-- The number of samples in an estimate. It is odd, so that a vote has no ties. -/
def samples : ℕ := 2 * (3 * P.n * (P.rounds + 1) * Fintype.card P.Choice * P.precision ^ 2) + 1

end Params

/-! ## Partial detectors (Section 3.4) -/

/-- The description of a partial detector. -/
structure Recipe {h : ℕ} (P : Params h) where
  /-- The practice error on which the solver failed. -/
  e : Str P.n
  /-- The trust in each position, once the detectors had been run on that error. -/
  trust : P.Trust
  /-- The positions that are never made uniform, the paper's `Ψₕ`. -/
  skipped : Finset (Fin P.n)
  /-- The weak spot `Ψ`. -/
  weak : Finset (Fin P.n)
  /-- The extra noise. -/
  ζ : P.Extra
  /-- The equation in which the solver feels the position. -/
  j : Fin P.m
  /-- The position. -/
  i : Fin P.n
  /-- The unknown error will be layer number `p + 1` inside the weak spot. -/
  p : Fin P.J
  /-- It will be layer number `q + 1` outside. -/
  q : Fin (P.layers (Fin.last h))

namespace Recipe
variable {h : ℕ} {P : Params h} (R : Recipe P) (solver : Solver P.k P.m)

/-- The level that the position had. -/
def level : Fin (h + 1) := R.trust R.i

/-- Every position outside the weak spot has at least `J'` layers. -/
def J' : ℕ := P.layers R.level

/-- Step 1. The test puts `z` in place of sum number `j`, gives the earlier sums uniform coefficients, and reports whether
the solver succeeds. The practice word is the error alone, so the message is 0. -/
def test (z : P.Row) : Law F2 :=
  (P.solve solver fun j =>
    if j = R.j then Law.pure z + P.filler R.ζ
    else P.equation R.e (if j < R.j then P.raise R.trust R.skippedᶜ else R.trust) R.ζ).map fun s => if s = 0 then 1 else 0

/-- Step 2. The positions that become uniform before `i` does, in the order of increasing level. -/
def earlier : Finset (Fin P.n) := {i | i ∉ R.skipped ∧ (R.trust i < R.level ∨ R.trust i = R.level ∧ i < R.i)}

/-- A bit whose bias is the change in the test's probability of success when position `i` is added to the sum `z`. -/
def probe (z : P.Row) : Law F2 :=
  (unif F2).bind fun c => (R.test solver (z + (fun a => c * P.G a R.i, 0))).map (· + c)

/-- Step 3. One layer inside the weak spot. -/
def inside : Law (Str P.n) := Law.pi fun i => if i ∈ R.weak then bernoulliBit P.η else 0

/-- One layer outside the weak spot. -/
def outside : Law (Str P.n) := Law.pi fun i => if i ∈ R.weak then 0 else bernoulliBit P.η

/-- What remains of a sum, once the earlier positions are uniform, without `J` layers inside and `J'` layers outside. -/
def remainder : Law (Str P.n) :=
  Law.pi fun i => P.coordinate (P.raise R.trust R.earlier i) (if i ∈ R.weak then P.J else R.J')

/-- Complete the first `p` and `q` layers, whose sum is `z`, with fresh ones; add `u` to the coefficients; and probe. -/
def reading (p q : ℕ) (u : Str P.k) (z : Str P.n) : Law F2 :=
  ((P.J - p) • R.inside + (R.J' - q) • R.outside + R.remainder).bind fun v => R.probe solver (P.sumOf R.e (z + v) + (u, 0))

/-- Two readings that share their first `p` and `q` layers. The bias is the second moment `V p q` of Lemma 3.9. -/
def agreement (p q : ℕ) : Law F2 :=
  (p • R.inside + q • R.outside).bind fun z => R.reading solver p q 0 z + R.reading solver p q 0 z

/-- Step 4. The same, but the next layer of the second reading is an unknown error `y`, of which we have `u = G y`. -/
def comparison (u : Str P.k) : Law F2 :=
  (R.p.val • R.inside + R.q.val • R.outside).bind fun z =>
    R.reading solver R.p R.q 0 z + R.reading solver (R.p + 1) (R.q + 1) u z

/-- The partial detector. On the input `G y`, it outputs its prediction of `y i`. -/
def detect (u : Str P.k) : Law F2 := majority fun _ : Fin P.samples => R.comparison solver u

/-- The practice error has weight at most `2w`, the position is neither skipped nor at the top level, and `q < J'`. -/
abbrev Usable : Prop :=
  hammingNorm R.e * grid P.n P.m P.T ≤ 2 * P.rate * P.n ∧ R.i ∉ R.skipped ∧ R.level ≠ Fin.last h ∧ R.q.val < R.J'

/-- Check by sampling that the second moment is noticeable, and that the next two layers hardly increase it (3.8). -/
def check : Law Bool :=
  (score P.samples (R.agreement solver R.p R.q)).bind fun V₀ =>
  (score P.samples (R.agreement solver (R.p + 1) R.q)).bind fun V₁ =>
  (score P.samples (R.agreement solver (R.p + 1) (R.q + 1))).map fun V₂ =>
    decide (R.Usable ∧ P.samples ≤ 2 * P.A ^ 2 * V₀ ∧ P.N * V₁ ≤ (P.N + 2) * V₀ ∧
      P.N ^ (R.level.val + 1) * V₂ ≤ (P.N ^ (R.level.val + 1) + 2) * V₁)

end Recipe

/-! ## Spreading the weak spots (Section 3.2) -/

/-- The load of a position grows by the factor `b` with each of the sets that contain it. -/
def load {n : ℕ} (b : ℕ) (spots : List (Finset (Fin n))) (i : Fin n) : ℕ := b ^ spots.countP (i ∈ ·)

/-- A set is admissible for a list if it carries at most the share `1 / b` of the load. This one inequality does the work of
the `r + 1` inequalities in Definition 3.3. -/
abbrev Admissible {n : ℕ} (b : ℕ) (spots : List (Finset (Fin n))) (Ψ : Finset (Fin n)) : Prop :=
  b * ∑ i ∈ Ψ, load b spots i ≤ ∑ i, load b spots i

/-! ## States (Definition 3.5) and practice (Section 3.5) -/

/-- What the decoder has collected for one position. -/
structure Dossier {h : ℕ} (P : Params h) where
  level : Fin (h + 1)
  /-- The partial detectors whose majority is the detector of the position. There are none at level 0. -/
  voters : List (Recipe P)
  /-- The partial detectors that have been found for the next level, the newest first. -/
  pending : List (Recipe P)

namespace Dossier
variable {h : ℕ} {P : Params h} (D : Dossier P)

/-- The detector. -/
def detect (solver : Solver P.k P.m) (u : Str P.k) : Law F2 :=
  majority fun t : Fin D.voters.length => D.voters[t].detect solver u

/-- The weak spots of the pending partial detectors. -/
def spots : List (Finset (Fin P.n)) := D.pending.map (·.weak)

/-- Store one more partial detector. When there are `K` of them, their majority raises the level. -/
def store (R : Recipe P) : Dossier P :=
  if D.pending.length + 1 < K h then ⟨D.level, D.voters, R :: D.pending⟩ else ⟨D.level + 1, R :: D.pending, []⟩

end Dossier

abbrev State {h : ℕ} (P : Params h) : Type := Fin P.n → Dossier P

/-- Run independent attempts, and return the lightest among their results and `x`. -/
def lightest {n : ℕ} {ι : Type} [Finite ι] [Coded ι] (x : Str n) (attempts : ι → Law (Str n)) : Law (Str n) :=
  (Law.pi attempts).map fun y => (x :: (allOf ι).map y).minOn hammingNorm (List.cons_ne_nil _ _)

namespace State
variable {h : ℕ} {P : Params h} (σ : State P) (solver : Solver P.k P.m)

/-- Run every detector once. A position is *flagged* if its bit is 1. -/
def flags (u : Str P.k) : Law (Str P.n) := Law.pi fun i => (σ i).detect solver u

/-- A position that is not flagged is trusted according to its level. -/
def trust (Φ : Str P.n) : P.Trust := fun i => if Φ i = 1 then 0 else (σ i).level

/-- The sets `Ψₗ` of (3.6): the errors, the flagged positions, and the positions below level `l` that could not store a new
partial detector. -/
def weakSpot (e Φ : Str P.n) : ℕ → Finset (Fin P.n)
  | 0 => {i | e i = 1 ∨ Φ i = 1}
  | l + 1 => {i | i ∈ weakSpot e Φ l ∨ (σ i).level.val = l ∧ ¬Admissible P.b (σ i).spots (weakSpot e Φ l)}

/-- The would-be partial detector from the practice pair `(e, Φ)`. -/
def candidate (e Φ : Str P.n) (c : P.Choice) : Recipe P where
  e := e
  trust := σ.trust Φ
  skipped := σ.weakSpot e Φ h
  weak := σ.weakSpot e Φ (σ c.2.2.1).level
  ζ := c.1
  j := c.2.1
  i := c.2.2.1
  p := c.2.2.2.1
  q := c.2.2.2.2

/-- Check all candidates from one pair, and store the first that passes, if any does. -/
def learn (e Φ : Str P.n) : Law (State P) :=
  (Law.pi fun c => (σ.candidate e Φ c).check solver).map fun passed =>
    ((allOf P.Choice).find? passed).elim σ fun c i =>
      if i = (σ.candidate e Φ c).i then (σ i).store (σ.candidate e Φ c) else σ i

/-- A *random pair*: an error and the positions flagged for it. -/
def pairs : Law (Str P.n × Str P.n) := P.noise.bind fun e => (σ.flags solver (P.G *ᵥ e)).map fun Φ => (e, Φ)

/-- One round of practice. -/
def practice : Law (State P) := (σ.pairs solver).bind fun pair => σ.learn solver pair.1 pair.2

/-- Decode `x` with the detectors of this state. They are run on `G x`, which is `G e` if the code is self-orthogonal. -/
def decode (x : Str P.n) : Law (Str P.n) :=
  (σ.flags solver (P.G *ᵥ x)).bind fun Φ =>
    lightest x fun t : P.Extra × Fin (2 * P.T * P.n) => P.trial solver x (σ.trust Φ) t.1

end State

namespace Params
variable {h : ℕ} (P : Params h) (solver : Solver P.k P.m)

/-- All levels are 0 and all lists are empty. -/
def start : State P := fun _ => ⟨0, [], []⟩

/-- For each `t < rounds`, practice for `t` rounds and then decode. -/
def decode (x : Str P.n) : Law (Str P.n) :=
  lightest x fun t : Fin P.rounds =>
    ((Law.pure P.start).steps (fun σ => State.practice σ solver) t).bind fun σ => State.decode σ solver x

end Params

/-- **The decoder.** It is not told the number of errors, so it tries all values of the two parameters that depend on it. -/
def decoder (h : ℕ) {n k m : ℕ} (T : ℕ) (G : Matrix (Fin k) (Fin n) F2) (pad : Matrix (Fin k) (Fin k) F2)
    (solver : Solver k m) (x : Str n) : Law (Str n) :=
  lightest x fun guess : Fin (grid n m T + 1) × Fin (n + 1) =>
    Params.decode (h := h) ⟨n, k, m, T, guess.1, guess.2, G, pad⟩ solver x

/-- What the decoder expects of its two matrices: the codewords are the words `s G`, and each has exactly one message `s`
that is orthogonal to the padding. -/
structure Presents {n k : ℕ} (G : Matrix (Fin k) (Fin n) F2) (pad : Matrix (Fin k) (Fin k) F2) (C : BinaryCode n) :
    Prop where
  mem : ∀ s, s ᵥ* G ∈ C
  message : ∀ c ∈ C, ∃ s, s ᵥ* G = c ∧ s ᵥ* pad = 0
  unique : ∀ s, s ᵥ* G = 0 → s ᵥ* pad = 0 → s = 0

end WorstCaseCodes
