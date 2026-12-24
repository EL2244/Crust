import MerklePuzzles.Definitions.Algorithms
import MerklePuzzles.Definitions.Construction.Parameters

/-!
# The function (Section 8)

Take a random weighted graph, some random masks and a secret clique. Output the graph, the masks, and the weight of the
clique modulo its weights in the masks. The one-way function does this many times over.

The graph has `k` parts of `b` vertices. A vertex stands for a way to split one group of the vertices of a cut problem,
so a clique stands for a cut.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Matrix

/-! ## Tables, and the family Φ -/

/-- The pair `p < p'` of parts that has the number `t`, when all `K = k.choose 2` such pairs are put in lexicographic
order. -/
def nthPair {k : ℕ} (t : Fin (k.choose 2)) : Fin k × Fin k :=
  let pairs : Finset (Fin k × Fin k) := {p | p.1 < p.2}
  ofLex ((pairs.map toLex.toEmbedding).orderEmbOfFin (by simp [pairs, Fintype.card_product_filter_lt]) t)

/-- A table labels each edge of the graph. It has a `b × b` array for each pair of parts. -/
abbrev EdgeTable (k b : ℕ) (V : Type) : Type := Fin (k.choose 2) → Fin b → Fin b → V

/-- A clique has one vertex in each part. -/
abbrev Clique (k b : ℕ) : Type := Fin k → Fin b

/-- The sum `U(j)` of the labels on the edges of a clique. -/
def weight {k b : ℕ} {V : Type} [AddCommMonoid V] (U : EdgeTable k b V) (j : Clique k b) : V :=
  ∑ t, U t (j (nthPair t).1) (j (nthPair t).2)

/-- The description, or index, of a member of the family: a table `U` and `r` masks. Their labels are vectors of length
`r + h`. -/
abbrev Description (k b r h : ℕ) (X : Type) : Type :=
  EdgeTable k b (Fin (r + h) → X) × (Fin r → EdgeTable k b (Fin (r + h) → X))

open Classical in
/-- **Definition 8.1.** The masks clear the first `r` coordinates of `U(j)`, and the value consists of the other `h`. -/
def Φ {k b r h : ℕ} {F : Type} [CommRing F] (s : Description k b r h F) (j : Clique k b) : Option (Fin h → F) :=
  let U' c := weight s.1 j (Fin.castAdd h c)
  let U'' c := weight s.1 j (Fin.natAdd r c)
  let R' := Matrix.of fun i c => weight (s.2 i) j (Fin.castAdd h c)
  let R'' := Matrix.of fun i c => weight (s.2 i) j (Fin.natAdd r c)
  if IsUnit R' then some (U'' - U' ᵥ* R'⁻¹ ᵥ* R'') else none

/-! ## Construction 8.2 -/

/-- The integer with the given binary digits, the lowest first. -/
def integer {ℓ : ℕ} (digits : Str ℓ) : ℕ := Nat.ofDigits 2 (.ofFn fun i => (digits i).val)

/-- A residue is written in binary. In particular, a string in `Str n` is written as its `n` bits. -/
instance (priority := high) {q : ℕ} : Written (ZMod q) := ⟨Nat.clog 2 q, fun z => .ofFn fun i => z.val.testBit i⟩

/-- The reduction will have `a ^ k` pieces and write the weights in base `B`. The paper writes `λ` for `copies`. -/
structure Parameters where
  (k a b B copies : ℕ)
  [b_ne_zero : NeZero b]

namespace Parameters
attribute [instance] b_ne_zero
variable (P : Parameters)

/-- The least prime with `q ≥ K B`. -/
def q : ℕ := leastPrime (P.k.choose 2 * P.B)

instance : Fact P.q.Prime := inferInstanceAs (Fact (leastPrime _).Prime)

/-- The least number with `q ^ κ ≥ 100 b ^ k`. -/
def κ : ℕ := Nat.clog P.q (100 * P.b ^ P.k)

/-- The length of the vectors: the least `d > κ` with `q ^ d ≥ 16 a ^ (k / 3)`. -/
def d : ℕ := max (P.κ + 1) (Nat.clog P.q (16 * P.a ^ (P.k / 3)))

/-- The number of tables in an index. -/
def D : ℕ := P.d - P.κ

/-- The number of coordinates of an index and a clique together. -/
def m : ℕ := P.D * P.k.choose 2 * P.b ^ 2 * P.d + P.k

/-- The number of bits from which each coordinate is drawn. -/
def ℓ : ℕ := Nat.clog 2 (200 * P.m * P.q * P.b)

/-- `D` tables of vectors of length `(D - 1) + (κ + 1) = d`. -/
abbrev Tables (X : Type) : Type := Description P.k P.b (P.D - 1) (P.κ + 1) X

/-- The `m ℓ` bits of the input from which one copy is drawn. -/
abbrev Seed : Type := P.Tables (Str P.ℓ) × (Fin P.k → Str P.ℓ)

set_option synthInstance.maxSize 512 in
instance : Finite P.Seed := inferInstance

/-- An index and a value. -/
abbrev Puzzle : Type := P.Tables (ZMod P.q) × Option (Fin (P.κ + 1) → ZMod P.q)

/-- Read the integers, and reduce them modulo `q` or modulo `b`. -/
def draw (z : P.Seed) : P.Tables (ZMod P.q) × Clique P.k P.b :=
  ((fun t u v c => integer (z.1.1 t u v c), fun i t u v c => integer (z.1.2 i t u v c)),
    fun p => Fin.ofNat P.b (integer (z.2 p)))

/-- **The one-way function.** -/
def f (z : Fin P.copies → P.Seed) : Fin P.copies → P.Puzzle := fun i =>
  let (s, j) := P.draw (z i)
  (s, Φ s j)

/-- The number of bits of an input. -/
def inputLength : ℕ := Written.length (Fin P.copies → P.Seed)

end Parameters

/-! ## The function for cuts -/

/-- The parameters for `N` vertices, from the proof of Theorem 7.2. A share `σ` of the vertices is left free, and all
the vertices are divided into `k` sets of about `C log N`. The lengths 0 and 1 are treated as 2. -/
def cutParameters (σ : ℚ) (C N : ℕ) : Parameters :=
  let N := max N 2
  let ν := C * Nat.clog 2 N
  let b := 2 ^ ⌊σ * ν⌋₊
  { k := 3 * ⌈(N : ℚ) / (3 * ν)⌉₊, a := 2 ^ ν / b, b := b, B := 2 ^ ν, copies := 2 * N }

/-- **The function `f_N`.** -/
abbrev cutFunction (σ : ℚ) (C N : ℕ) := (cutParameters σ C N).f

end MaxCutOneWay
