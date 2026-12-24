import Mathlib
import Shared.Probability.Fourier.Definitions

/-!
# Branching programs and the product of five field elements

From the shared library come `Law α`, a finitely supported probability distribution, with its probabilities `μ.pr` and
expectations `μ.ex`; the uniform distribution `unif`; and `bitSign b`, which is `(-1)ᵇ`. The field and its bases are Mathlib's.
-/

noncomputable section

namespace BranchingTimeSpace

/-- Bits are added modulo 2. -/
abbrev Bit := ZMod 2

/-! ## Branching programs (Definition 1.1) -/

variable {ι V : Type}

/-- One layer of a program, with nodes `V`. Each node names the position in `ι` that it reads, and has one edge into the
next layer for each value of that bit. -/
structure Layer (ι V : Type) where
  query : V → ι
  next : V → Bit → V

/-- The node reached from `v` by following the edges of the given layers on the input `x`. -/
def run : List (Layer ι V) → (ι → Bit) → V → V
  | [], _, v => v
  | layer :: rest, x, v => run rest x (layer.next v (x (layer.query v)))

/-- A deterministic branching program on inputs `ι → Bit`. The nodes of every layer are numbered below `width`; some may
be unreachable. After the layers that read comes a last one, whose nodes are labeled by outputs. -/
structure Program (ι : Type) where
  width : ℕ
  start : Fin width
  layers : List (Layer ι (Fin width))
  output : Fin width → Bit

/-- The output on the input `x`. -/
def Program.eval (P : Program ι) (x : ι → Bit) : Bit := P.output (run P.layers x P.start)

/-- The program has time at most `T` and space at most `S`. -/
structure Program.RunsIn (P : Program ι) (T S : ℝ) : Prop where
  time : P.layers.length ≤ T
  space : P.width ≤ (2 : ℝ) ^ S

/-- A randomized program is a distribution on programs, so that its coins cost neither time nor space. -/
abbrev Randomized (ι : Type) := Law (Program ι)

/-- Whatever the coins, the time is at most `T` and the space at most `S`. -/
def Randomized.RunsIn (R : Randomized ι) (T S : ℝ) : Prop := ∀ P ∈ R.support, P.RunsIn T S

/-- On every input, the output is `f x` with probability at least 2/3. -/
def Randomized.Computes (R : Randomized ι) (f : (ι → Bit) → Bit) : Prop := ∀ x, 2 / 3 ≤ R.pr fun P => P.eval x = f x

/-- The probability of the output `f x`, over a uniform input `x` and the coins. -/
def Randomized.success [Finite ι] (R : Randomized ι) (f : (ι → Bit) → Bit) : ℝ :=
  (unif (ι → Bit)).ex fun x => R.pr fun P => P.eval x = f x

/-! ## The function -/

/-- The `n = 5N` input positions, in five blocks of `N`. -/
abbrev Position (N : ℕ) := Fin 5 × Fin N

abbrev Input (N : ℕ) := Position N → Bit

/-- A basis over `𝔽₂` of the field with `2ᴺ` elements, in which to write those elements as `N` bits. -/
abbrev FieldBasis (N : ℕ) := Module.Basis (Fin N) Bit (GaloisField 2 N)

variable {N : ℕ}

/-- The basis is `1, θ, θ², …` for some `θ`, as in Mathlib's `PowerBasis`. -/
def IsPolynomialBasis (β : FieldBasis N) : Prop := ∃ θ : GaloisField 2 N, ∀ i, β i = θ ^ i.val

/-- The field element that is written in block `j` of the input. -/
def factor (β : FieldBasis N) (x : Input N) (j : Fin 5) : GaloisField 2 N := ∑ i, x (j, i) • β i

/-- The paper's `Prod`: the first bit of the product of the five factors. -/
def prodBit [NeZero N] (β : FieldBasis N) (x : Input N) : Bit := β.repr (∏ j, factor β x j) 0

/-! ## The fourth derivative (Section 3)

These two definitions occur in the lemmas only, and not in the main results. -/

/-- The paper's `e(u)`: the sum of the unit vectors at a list `u` of `m` positions in block `j`, one of the first four. -/
def flips {m : ℕ} (j : Fin 4) (u : Fin m → Fin N) : Input N := ∑ t, Pi.single (j.castSucc, u t) 1

/-- The bias of the fourth derivative of `f` in four random directions, the `j`-th made of `2m` flips in block `j`. -/
def Δ [NeZero N] (m : ℕ) (f : Input N → Bit) : ℝ :=
  (unif (Fin 4 → Fin (2 * m) → Fin N)).ex fun u => (unif (Input N)).ex fun x =>
    ∏ ω : Fin 4 → Bit, bitSign (f (x + ∑ j, ω j • flips j (u j)))

end BranchingTimeSpace
