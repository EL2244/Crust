import Mathlib
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.LinearAlgebra.Definitions.Growth
/-!
# The model

Computation is free, and only calls to oracles are counted. From the shared library come the strings `Str k` of `k` bits,
finite probability (`Law`, with `pr` and `ex`; `unif` is the uniform law, and `law X` that of `X` on a uniform argument),
the random `examples` of a function, `PolyBounded`, `Superpolynomial` and `ExponentAtMost`. Its `Negligible` is Mathlib's
`SuperpolynomialDecay`.
-/
noncomputable section
namespace PRFDepth
open Cryptography Shared Filter

/-! ## Rounds of calls -/

/-- A parallel decision tree with outputs in `α`, for an oracle that answers the call `q` with an element of `R q`. An
internal node is a round of calls, and its children correspond to the answers. -/
inductive ParallelTree {Q : Type} (R : Q → Type) (α : Type) : Type
  | leaf (output : α)
  | round (calls : Finset Q) (next : (∀ q : calls, R q) → ParallelTree R α)

section
variable {Q α : Type} {R : Q → Type}

/-- The output of the tree with the oracle `O`. -/
def ParallelTree.run (O : ∀ q, R q) : ParallelTree R α → α
  | leaf a => a
  | round _ next => (next fun q => O q).run O

/-- Whatever the answers are, there are at most `r` rounds of at most `w` calls, all of them `allowed`. -/
def ParallelTree.Within : ParallelTree R α → (r w : ℕ) → (allowed : Q → Prop) → Prop
  | leaf _, _, _, _ => True
  | round _ _, 0, _, _ => False
  | round calls next, r + 1, w, allowed => calls.card ≤ w ∧ (∀ q ∈ calls, allowed q) ∧ ∀ a, (next a).Within r w allowed

/-- One such tree computes `F O` for every oracle `O`. -/
def InRounds (r w : ℕ) (allowed : Q → Prop) (F : (∀ q, R q) → α) : Prop :=
  ∃ t : ParallelTree R α, t.Within r w allowed ∧ ∀ O, t.run O = F O

end

/-! ## Constructions -/

/-- A point `⟨k, z⟩` is a string `z` with its length `k`. -/
abbrev Point : Type := Σ k, Str k

/-- An oracle is a family of functions from `k` bits to `m k` bits, one for each `k`. -/
abbrev Oracle (m : ℕ → ℕ) : Type := ∀ p : Point, Str (m p.1)

/-- At each security parameter `n`, a construction turns a secret key and a public input into an output, with the help of
the oracle. For a generator, the key is the seed and the input is the public string (a one-point `Domain` means none). -/
structure Construction (m : ℕ → ℕ) where
  Domain : ℕ → Type
  [finite : ∀ n, Finite (Domain n)]
  [nonempty : ∀ n, Nonempty (Domain n)]
  keyLength : ℕ → ℕ
  outputLength : ℕ → ℕ
  eval : ∀ n, Oracle m → Str (keyLength n) → Domain n → Str (outputLength n)

attribute [instance] Construction.finite Construction.nonempty

variable {m : ℕ → ℕ}

/-- One evaluation at `n` takes at most `r n` rounds of at most `w n` calls, of length at most `l n`. -/
def Construction.Within (F : Construction m) (r w l : ℕ → ℕ) : Prop :=
  ∀ n key x, InRounds (r n) (w n) (fun p : Point => p.1 ≤ l n) fun f : Oracle m => F.eval n f key x

/-- One evaluation takes at most `r n` rounds of polynomially many calls of polynomial length. -/
def Construction.HasRounds (F : Construction m) (r : ℕ → ℕ) : Prop :=
  ∃ w l, PolyBounded w ∧ PolyBounded l ∧ F.Within r w l

/-- The sizes are those of a pseudorandom function: short keys, a large domain, and at least one bit of output. -/
structure Construction.HasPRFSizes (F : Construction m) : Prop where
  key : PolyBounded F.keyLength
  domain : Superpolynomial fun n => Nat.card (F.Domain n)
  output : ∀ᶠ n in atTop, 0 < F.outputLength n

/-! ## Security games -/

/-- A notion of security, for the oracle or for a construction. At each parameter `n` the adversary is an arbitrary
function. The game says what it reads, what it returns, and what advantage it has. -/
structure Game (m : ℕ → ℕ) where
  Input : ℕ → Type
  Output : ℕ → Type
  advantage : Oracle m → ∀ n, (Input n → Output n) → ℝ

/-- An adversary for all parameters. It may be slow, and when it is chosen after the oracle it may depend on all of it. -/
abbrev Game.Adversary (G : Game m) : Type := ∀ n, G.Input n → G.Output n

/-- The probability that `D` accepts a real sample, minus the probability that it accepts an ideal one. -/
def gap {U : Type} (real ideal : Law U) (D : U → Bool) : ℝ := real.pr (D · = true) - ideal.pr (D · = true)

/-- The oracle as a pseudorandom generator: its output on a uniform seed is to be told from a uniform string. -/
abbrev pseudorandomness (m : ℕ → ℕ) : Game m where
  Input k := Str (m k)
  Output _ := Bool
  advantage f k := gap (law fun z : Str k => f ⟨k, z⟩) (unif _)

/-- A length-preserving oracle as a one-way function: any preimage of its output on a uniform input is to be found. -/
abbrev oneWayness : Game fun k => k where
  Input k := Str k
  Output k := Str k
  advantage f k I := (unif (Str k)).pr fun z => f ⟨k, I (f ⟨k, z⟩)⟩ = f ⟨k, z⟩

/-- A construction as a generator: a uniform public string with the output on a uniform seed, against a uniform pair. -/
abbrev Construction.prgGame (G : Construction m) : Game m where
  Input n := G.Domain n × Str (G.outputLength n)
  Output _ := Bool
  advantage f n := gap ((unif (G.Domain n)).bind fun c => law fun seed => (c, G.eval n f seed c)) (unif _)

/-- A construction as a weak pseudorandom function: `p n` independent uniform points with their values under a uniform
key, against the same for a uniform function. -/
abbrev Construction.weakPRFGame (F : Construction m) (p : ℕ → ℕ) : Game m where
  Input n := Fin (p n) → F.Domain n × Str (F.outputLength n)
  Output _ := Bool
  advantage f n := gap ((law (F.eval n f)).bind (examples (p n))) ((unif _).bind (examples (p n)))

/-- An adaptive adversary `A` maps the answers so far to its next query and its present verdict. This is its verdict after
`p` more queries to `O`. -/
def interact {X Y : Type} (A : List Y → X × Bool) (O : X → Y) : (p : ℕ) → (answers : List Y) → Bool
  | 0, ys => (A ys).2
  | p + 1, ys => interact A O p (ys ++ [O (A ys).1])

/-- A construction as an ordinary pseudorandom function: the adversary has `p n` coins and makes `p n` adaptive queries,
either to the function with a uniform key or to a uniform function. A reduction that calls this adversary sets its coins
and its answers, and so can rewind it. -/
abbrev Construction.prfGame (F : Construction m) (p : ℕ → ℕ) : Game m where
  Input n := Str (p n) × List (Str (F.outputLength n))
  Output n := F.Domain n × Bool
  advantage f n A := (unif (Str (p n))).ex fun coins =>
    gap (law (F.eval n f)) (unif _) fun O => interact (fun ys => A (coins, ys)) O (p n) []

/-! ## Reductions -/

/-- A reduction calls the oracle, and it calls an adversary for the game `G`. -/
inductive Game.Call (G : Game m) : Type
  | oracle (p : Point)
  | adversary (n : ℕ) (x : G.Input n)

variable {G H : Game m}

/-- The length of a call. A call to the adversary is charged only for writing `n` in unary. -/
def Game.Call.length : G.Call → ℕ
  | oracle p => p.1
  | adversary n _ => n

/-- The possible answers to a call. -/
abbrev Game.Answer (G : Game m) : G.Call → Type
  | .oracle p => Str (m p.1)
  | .adversary n _ => G.Output n

/-- The answers that `f` and `A` give. -/
def Game.answers (G : Game m) (f : Oracle m) (A : G.Adversary) : ∀ q, G.Answer q
  | .oracle p => f p
  | .adversary n x => A n x

/-- A reduction plays the game `H` with the help of an adversary for `G`. For each length, outcome of its coins and
challenge it is an arbitrary tree. So it is computationally unbounded, and may have advice that is independent of the
oracle and the adversary. -/
structure Reduction (G H : Game m) where
  Coins : ℕ → Type
  coins : ∀ k, Law (Coins k)
  tree : ∀ k, Coins k → H.Input k → ParallelTree G.Answer (H.Output k)

namespace Reduction

/-- The advantage at the length `k`, on average over the coins. -/
def advantage (R : Reduction G H) (f : Oracle m) (A : G.Adversary) (k : ℕ) : ℝ :=
  (R.coins k).ex fun c => H.advantage f k fun y => (R.tree k c y).run (G.answers f A)

/-- At the length `k` the reduction makes at most `S` calls, one after another, all of them `allowed`. -/
def Within (R : Reduction G H) (k S : ℕ) (allowed : G.Call → Prop) : Prop := ∀ c y, (R.tree k c y).Within S 1 allowed

/-- The reduction makes polynomially many calls of polynomial length. -/
def IsPolynomial (R : Reduction G H) : Prop := ∃ S, PolyBounded S ∧ ∀ k, R.Within k (S k) (·.length ≤ S k)

/-- The reduction has an inverse-polynomial advantage, of either sign, at infinitely many lengths. -/
def Wins (R : Reduction G H) (f : Oracle m) (A : G.Adversary) : Prop := ¬Negligible (R.advantage f A)

end Reduction

/-! ## Fully black-box constructions -/

/-- `A` has advantage at least `1 / n ^ c` at infinitely many `n`. -/
def Game.Breaks (G : Game m) (c : ℕ) (f : Oracle m) (A : G.Adversary) : Prop :=
  ∃ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ c ≤ G.advantage f n (A n)

/-- One polynomial reduction wins `H` for every oracle and every adversary that breaks `G` with advantage `1 / n ^ c`. -/
def Game.ReducesTo (G : Game m) (c : ℕ) (H : Game m) : Prop :=
  ∃ R : Reduction G H, R.IsPolynomial ∧ ∀ f A, G.Breaks c f A → R.Wins f A

/-- For every list of polynomial reductions there are an oracle and an adversary that breaks `G` and helps none of them.
One list can hold every uniform machine, cut off at every polynomial. -/
def Game.Defeats (G : Game m) (c : ℕ) (H : Game m) : Prop :=
  ∀ R : ℕ → Reduction G H, (∀ i, (R i).IsPolynomial) → ∃ f A, G.Breaks c f A ∧ ∀ i, ¬(R i).Wins f A

/-- A fully black-box generator from the assumption `H`. The reduction may depend on the adversary's advantage. -/
def Construction.IsPRGFrom (G : Construction m) (H : Game m) : Prop := ∀ c, G.prgGame.ReducesTo c H

/-- A fully black-box weak pseudorandom function. The reduction may also depend on the number of samples. -/
def Construction.IsWeakPRFFrom (F : Construction m) (H : Game m) : Prop := ∀ c, (F.weakPRFGame (· ^ c)).ReducesTo c H

/-- A fully black-box pseudorandom function. The reduction may also depend on the number of queries. -/
def Construction.IsPRFFrom (F : Construction m) (H : Game m) : Prop := ∀ c, (F.prfGame (· ^ c)).ReducesTo c H

/-- There is a fully black-box pseudorandom function from `H` with `r n` rounds. -/
def PRFInRounds (H : Game m) (r : ℕ → ℕ) : Prop := ∃ F : Construction m, F.HasPRFSizes ∧ F.HasRounds r ∧ F.IsPRFFrom H

/-- There is a fully black-box weak pseudorandom function from `H` with `r n` rounds. -/
def WeakPRFInRounds (H : Game m) (r : ℕ → ℕ) : Prop :=
  ∃ F : Construction m, F.HasPRFSizes ∧ F.HasRounds r ∧ F.IsWeakPRFFrom H

/-- `r n = ω(log n)`. -/
def Superlogarithmic (r : ℕ → ℕ) : Prop := (fun n : ℕ => Real.log n) =o[atTop] fun n => (r n : ℝ)

end PRFDepth
