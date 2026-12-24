import Shared.Cryptography.Definitions.NoisyEquations

/-!
# LWE, LWR and the key exchange

A `Law α` is a distribution of finite support on `α`, and `unif α` is the uniform one. Experiments are written as `do`
blocks. The shared library's `lwe q n m χ` has a uniform `m × n` matrix `A`, a uniform secret `s` and independent errors
`e` from `χ`. Its `sample` is the law of `(A, A s + e)`, and `planted` is that of `((A, A s + e), s)`.
-/

noncomputable section
namespace OneUnknown
open Matrix Cryptography

/-! ## Solvers and their advantage -/

/-- A solver is any randomized map from instances to answers. -/
abbrev Solver (X Y : Type) := X → Law Y

/-- A problem is given by the advantage that each solver has on it. -/
abbrev Problem (X Y : Type) := Solver X Y → ℝ

variable {X Y : Type}

/-- The decision problem of telling a real instance from a random one. -/
def distinguish (real random : Law X) : Problem X Bool :=
  fun D => |(real.bind D).mass true - (random.bind D).mass true|

/-- The decision problem of telling a real instance from a uniform one. -/
def versusUniform [Finite X] [Nonempty X] (real : Law X) : Problem X Bool := distinguish real (unif X)

/-- The search problem of finding `y` from `x`, where `(x, y)` is drawn from `planted`. -/
def find (planted : Law (X × Y)) : Problem X Y :=
  fun D => planted.ex fun (x, y) => (D x).mass y

/-! ## Errors -/

/-- A law on the integers, read modulo `q`. -/
def modulo (q : ℕ) (ψ : Law ℤ) : Law (ZMod q) := ψ.map Int.cast

/-- The sum of two independent draws, the paper's `ψ * ψ'`. -/
def convolution (ψ ψ' : Law ℤ) : Law ℤ := do
  let e ← ψ
  let e' ← ψ'
  pure (e + e')

/-- The uniform law on the `k` consecutive integers that end at `last`. -/
def interval (k : ℕ) [NeZero k] (last : ℤ) : Law ℤ := do
  let i ← unif (Fin k)
  pure (last - i.val)

/-- The sum of `flips` fair bits, minus `shift`. -/
def fairBits (flips : ℕ) (shift : ℤ) : Law ℤ := do
  let heads ← binomial flips (1 / 2)
  pure (heads - shift)

/-- The centered binomial law `Bin_η`. -/
def centeredBinomial (η : ℕ) : Law ℤ := fairBits (2 * η) η

/-- Every value of `ψ` lies in `[-η, η]`. -/
def Narrow (η : ℕ) (ψ : Law ℤ) : Prop := ∀ e ∈ ψ.support, |e| ≤ η

/-- Each of `e ≥ 0` and `e ≤ 0` has probability at least one half. -/
def MedianZero (ψ : Law ℤ) : Prop := 1 / 2 ≤ ψ.pr (0 ≤ ·) ∧ 1 / 2 ≤ ψ.pr (· ≤ 0)

/-- The probability that a draw from `χ` is not a unit, the paper's `ν_χ`. -/
def nonUnit {q : ℕ} (χ : Law (ZMod q)) : ℝ := χ.pr (¬ IsUnit ·)

/-- The fraction of the residues modulo `q` that are not units. -/
def ν (q : ℕ) [NeZero q] : ℝ := nonUnit (unif (ZMod q))

/-! ## Rounding -/

/-- Rounding from `ZMod q` to `ZMod p` with the offset `o`: `⌊(p x + o) / q⌋ mod p`. -/
def roundTo {q : ℕ} (p : ℕ) (o : ℤ) (x : ZMod q) : ZMod p := ((p * x.val + o) / q : ℤ)

/-- The paper's `ξ`, for `q = k p`: the uniform law on the `k` consecutive integers that end at `⌊o / p⌋`. -/
def roundingError (k p : ℕ) [NeZero k] (o : ℤ) : Law ℤ := interval k (o / p)

/-- Turn `(A, b)` into `(A, ⌊b⌉ₚ)`. -/
def roundLabels {ι : Type} {q : ℕ} (p : ℕ) (o : ℤ) (x : X × (ι → ZMod q)) : X × (ι → ZMod p) :=
  (x.1, roundTo p o ∘ x.2)

/-! ## The problems, with `n` unknowns and `m` samples -/

section
variable (n m q : ℕ) [NeZero q]

/-- Definition 3.1: tell `(A, A s + e)` from uniform. -/
def LWE (ψ : Law ℤ) := versusUniform (lwe q n m (modulo q ψ)).sample

/-- Find `s` from `(A, A s + e)`. -/
def searchLWE (ψ : Law ℤ) := find (lwe q n m (modulo q ψ)).planted

variable (p : ℕ) (o : ℤ)

/-- The instance `(A, ⌊A s⌉ₚ)`, together with its secret `s`. -/
def plantedLWR : Law ((Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod p)) × (Fin n → ZMod q)) := do
  let A ← unif (Matrix (Fin m) (Fin n) (ZMod q))
  let s ← unif (Fin n → ZMod q)
  pure ((A, roundTo p o ∘ (A *ᵥ s)), s)

/-- Definition 3.2: tell `(A, ⌊A s⌉ₚ)` from `(A, ⌊b⌉ₚ)` for uniform `b`. -/
def LWR := distinguish ((plantedLWR n m q p o).map Prod.fst)
  ((unif (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q))).map (roundLabels p o))

/-- Find `s` from `(A, ⌊A s⌉ₚ)`. -/
def searchLWR := find (plantedLWR n m q p o)

/-- Tell `(A, ⌊A s + e⌉ₚ)` from uniform, where `s` is drawn from `σ` and the entries of `e` from `ψ`. -/
def roundedLWE [NeZero p] (σ : Law (Fin n → ZMod q)) (ψ : Law ℤ) := versusUniform do
  let A ← unif (Matrix (Fin m) (Fin n) (ZMod q))
  let s ← σ
  let e ← (modulo q ψ).iid (Fin m)
  pure (A, roundTo p o ∘ (A *ᵥ s + e))

end

/-! ## The key exchange of Section 5.3 -/

/-- A matrix with independent entries from `ψ`. -/
def randomMatrix (rows columns : ℕ) (ψ : Law ℤ) : Law (Matrix (Fin rows) (Fin columns) ℤ) :=
  ((ψ.iid (Fin columns)).iid (Fin rows)).map Matrix.of

/-- One run of the exchange, with secrets from `ξ`. The result is Alice's secret `X`, followed by the public matrix
`A`, Alice's message `C`, Bob's message `B` and Bob's pad `K`. -/
def exchange (N l l' q p t : ℕ) [NeZero q] (o o' : ℤ) (ξ : Law ℤ) :
    Law (Matrix (Fin l) (Fin N) ℤ × Matrix (Fin N) (Fin N) (ZMod q) × Matrix (Fin l) (Fin N) (ZMod p) ×
      Matrix (Fin N) (Fin l') (ZMod p) × Matrix (Fin l) (Fin l') (ZMod t)) := do
  let A ← unif (Matrix (Fin N) (Fin N) (ZMod q))
  let X ← randomMatrix l N ξ
  let S ← randomMatrix N l' ξ
  let C := (X.map (Int.cast : ℤ → ZMod q) * A).map (roundTo p o)
  let B := (A * S.map (Int.cast : ℤ → ZMod q)).map (roundTo p o)
  let K := (C * S.map (Int.cast : ℤ → ZMod p)).map (roundTo t o')
  pure (X, A, C, B, K)

end OneUnknown
