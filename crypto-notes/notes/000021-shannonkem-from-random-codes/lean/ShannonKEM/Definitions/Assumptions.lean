import ShannonKEM.Definitions.QuantumPrograms
/-!
# Decoding a random code

The only assumption, in a classical and a quantum form.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum
open scoped Matrix

/-- The problem SD(n, r, t): given a uniform `r × n` matrix `H` and the syndrome `H e` of a uniform
vector `e` of weight `t`, find `e`. -/
structure SD where (n r t : ℕ)

/-- A hash query counts as 2^17.2 gates in 194 layers, about one evaluation of Keccak-f. -/
def hashGates : ℕ := 150562

/-- A quantum decoding algorithm has a random function `R(z, x)` of its own. As in the paper, the 512 bits
of `z` are free, and `x` is one block of 1088 bits. Together they are an input of 1600 bits. -/
abbrev solverQueries : QuantumInterface where
  Kind := Unit
  Query _ := Fin 1600
  Answer _ := Fin 1088
  cost _ := hashGates
  hash := ()
  hashLayers := 194

namespace SD
variable (p : SD)

/-- The positions of the matrix and the syndrome. -/
abbrev Instance : Type := Fin p.r × Fin p.n ⊕ Fin p.r

/-- The vectors of weight `t`. -/
def errors : Finset (Bits (Fin p.n)) := {e | hammingNorm e = p.t}

/-- The success probability of an algorithm that outputs `e` on the instance `x` with probability
`outputs x e`. -/
def success (outputs : Bits p.Instance → Bits (Fin p.n) → ℝ) : ℝ :=
  (∑ e ∈ p.errors, (unif (Matrix (Fin p.r) (Fin p.n) Bit)).ex fun H =>
    outputs ((fun (i, j) => H i j) ⧺ H *ᵥ e) e) / p.errors.card

/-- **The classical assumption.** No program of cost `W` succeeds with probability 1/2. -/
def IsHard (W : ℝ) : Prop :=
  ∀ M : ClassicalProgram noQueries p.Instance (Fin p.n), M.cost ≤ W →
    p.success (fun x e => if M.eval x = e then 1 else 0) < 1 / 2

/-- **The quantum assumption.** No program succeeds with probability 1/2 if its gates times its depth
are at most `Ξ`, its classical cost is at most `W` and its depth is at most `maxDepth`. In the
product, the depth counts as at least 2^40. -/
def IsQuantumHard (Ξ W maxDepth : ℝ) : Prop :=
  ∀ M : QuantumProgram solverQueries p.Instance (Fin p.n),
    M.depth ≤ maxDepth → (M.gates * max M.depth (2 ^ 40) : ℕ) ≤ Ξ → M.classicalCost ≤ W →
    p.success (fun x e => (unif (Bits (Fin 1600) → Bits (Fin 1088))).ex fun R =>
      M.prob (fun _ => R) x e) < 1 / 2

/-- One iteration of Prange's algorithm succeeds with probability `1 / prange`. -/
def prange : ℝ := p.n.choose p.t / p.r.choose p.t

/-- The classical baseline: the number of Prange's iterations for success probability 1/2. -/
def baseline : ℝ := Real.log 2 * p.prange

/-- The quantum baseline: gates times depth for Grover's search on Prange's algorithm, if a whole
iteration counts as one gate. -/
def quantumBaseline : ℝ := (Real.pi / 8) ^ 2 * p.prange

end SD
end ShannonKEM.KEM
