import Mathlib
import Shared.Complexity.Definitions.CircuitClasses
import Shared.Probability.Fourier.Definitions
import Shared.Algebra.MvPolynomial.Defs

/-!
# Definitions

A bit is an element of `ZMod 2`, and an input with variables `V` is a function `V → ZMod 2`. Circuits, probabilities, degrees and
Fourier coefficients are those of the shared library.
-/

noncomputable section

namespace AC0OfParities

open Complexity Filter

variable {Ω V : Type}

/-- The wires of a circuit carry values in `Bool`. This and `ofBool` convert between the two kinds of bits. -/
def toBool (b : ZMod 2) : Bool := b = 1

def ofBool (b : Bool) : ZMod 2 := if b then 1 else 0

/-! ## The hard functions -/

/-- The inner product of `x = z ∘ .inl` and `y = z ∘ .inr`. -/
def IP (m : ℕ) (z : Fin m ⊕ Fin m → ZMod 2) : ZMod 2 := ∑ i, z (.inl i) * z (.inr i)

/-- The generalized inner product: the sum of `m` ANDs on disjoint blocks of `r` variables. -/
def GIP (m r : ℕ) (z : Fin m × Fin r → ZMod 2) : ZMod 2 := ∑ i, ∏ j, z (i, j)

/-- The strings `xy` in which `x` and `y` have the same length and inner product 1. -/
def innerProductLanguage : Lang :=
  {s | ∃ (m : ℕ) (x y : Fin m → Bool), s = List.ofFn x ++ List.ofFn y ∧ ∑ i, ofBool (x i) * ofBool (y i) = 1}

/-! ## What a circuit may read -/

/-- The polynomials over `F₂` of degree at most `D`. -/
def polynomials (V : Type) (D : ℕ) : Set ((V → ZMod 2) → ZMod 2) := {p | HasDegreeLE p D}

/-- A parity is a sum of input bits or its negation, that is, an affine function. -/
abbrev parities (V : Type) := polynomials V 1

/-- The functions `p(x) + q(y)`, where `p` has degree at most `D` and `q` has degree at most `E`. -/
def splitPolynomials (m D E : ℕ) : Set ((Fin m ⊕ Fin m → ZMod 2) → ZMod 2) :=
  {a | ∃ p ∈ polynomials (Fin m) D, ∃ q ∈ polynomials (Fin m) E, a = fun z => p (z ∘ .inl) + q (z ∘ .inr)}

/-- The bits of `x`, `y`, `g(x)` and `g'(y)`. -/
def preprocessedBits {m n n' : ℕ} (g : (Fin m → ZMod 2) → Fin n → ZMod 2) (g' : (Fin m → ZMod 2) → Fin n' → ZMod 2) :
    Set ((Fin m ⊕ Fin m → ZMod 2) → ZMod 2) :=
  Set.range (fun v z => z v) ∪ Set.range (fun i z => g (z ∘ .inl) i) ∪ Set.range fun i z => g' (z ∘ .inr) i

/-! ## Circuits -/

/-- **Definition 1.1**, for any set `A` of inputs. A circuit of at most `s` AND and OR gates of unbounded fan-in, of depth at
most `h`, computes `f` when it is given the values of all the functions in `A`. Negations are free, which only strengthens a
lower bound. -/
def HasCircuit (A : Set (Ω → ZMod 2)) (f : Ω → ZMod 2) (s h : ℕ) : Prop :=
  ∃ C : (A → Bool) → Bool, InSizeDepth .andOr C s h ∧ ∀ z, C (fun a => toBool (a.1 z)) = toBool (f z)

/-- The class `AC⁰ ∘ ⊕`: polynomial size and constant depth, with all parities as inputs. -/
def AC0Parity : Set Lang := {L | ∃ k h : ℕ, ∀ᶠ n in atTop,
  HasCircuit (parities (Fin n)) (fun z => ofBool (atLength L n fun i => toBool (z i))) (n ^ k) h}

/-! ## Advantage -/

section
variable [Finite Ω] [Nonempty Ω]

/-- The advantage of `C` in guessing `f` on a uniform input. -/
def advantage (C f : Ω → ZMod 2) : ℝ := |((unif Ω).pr fun z => C z = f z) - 1 / 2|

/-- `|Pr[C = 1 | f = 1] - Pr[C = 1 | f = 0]|`, the quantity in Rothblum's assumption for one bit of output. -/
def distinguishingAdvantage (C f : Ω → ZMod 2) : ℝ :=
  |((unif Ω).cond (f · = 1)).pr (C · = 1) - ((unif Ω).cond (f · = 0)).pr (C · = 1)|

/-- The law of `C z`, for a uniform `z` with `f z = b`. -/
def lawGiven {β : Type} (C : Ω → β) (f : Ω → ZMod 2) (b : ZMod 2) : Law β := ((unif Ω).cond (f · = b)).map C

/-- The three bounds (a), (b), (c) of Theorems 6.1 and 7.1 hold for `f`, against circuits with inputs in `A`.
The parameter `ν` plays the role of the number of variables. -/
def Hard (A : Set (Ω → ZMod 2)) (f : Ω → ZMod 2) (ν : ℝ) : Prop :=
  ∀ (C : Ω → ZMod 2) (ℓ h w : ℕ), 1 ≤ ℓ → w = (10 * ℓ ^ 2) ^ h → HasCircuit A C (2 ^ ℓ) h →
    advantage C f ≤ 1 / 2 ^ ℓ + w / √ν ∧
    advantage C f ≤ 1 / 2 ^ ℓ + 1 / 2 ^ ⌊ν / (100 * w ^ 2)⌋₊ ∧
    ∀ t : ℕ, 2 ≤ ℓ → 100 * t ^ 3 * w ^ 2 ≤ ν → advantage C f ≤ 2 * Real.exp (-t / 8)

end

/-! ## Granularity and probabilistic polynomials -/

/-- **Definition 2.1.** All the Fourier coefficients of `2 ^ w * F` are integers. -/
def Granular [Fintype V] (w : ℕ) (F : (V → ZMod 2) → ℝ) : Prop := ∀ a, ∃ n : ℤ, 2 ^ w * Cube.coeffAt F a = n

/-- `P` is a polynomial with integer coefficients, of degree at most `w`, in the members of `A`, read as the integers 0 and 1. -/
def IsPolynomialIn (A : Set (Ω → ZMod 2)) (P : Ω → ℤ) (w : ℕ) : Prop :=
  HasDegreeLEIn (fun z (a : A) => ((a.1 z).val : ℤ)) P w

/-- A random polynomial of this kind equals `f` at each input, except with probability `ε`. -/
def HasProbabilisticPolynomial (A : Set (Ω → ZMod 2)) (f : Ω → ZMod 2) (w : ℕ) (ε : ℝ) : Prop :=
  ∃ μ : Law (Ω → ℤ), (∀ P ∈ μ.support, IsPolynomialIn A P w) ∧ ∀ z, (μ.pr fun P => P z ≠ (f z).val) ≤ ε

/-! ## For Lemma 7.2 -/

/-- The real `D`-th root of 2. -/
def ϖ (D : ℕ) : ℝ := 2 ^ (D : ℝ)⁻¹

/-- The ring `ℤ[ϖ]`. -/
def 𝓡 (D : ℕ) : Subring ℝ := .closure {ϖ D}

/-- The ring `Λ` of Section 7: the span over `𝓡` of the monomials, where the variable `v` carries the factor `ϖ ^ ω v`. -/
def weightedSpan (D : ℕ) (ω : V → ℕ) : Submodule (𝓡 D) ((V → ZMod 2) → ℝ) :=
  .span (𝓡 D) (Set.range fun (S : Finset V) z => ∏ v ∈ S, ϖ D ^ ω v * ((z v).val : ℝ))

/-- For a uniform `τ` on a block of `r ≥ 1` variables, this is `1` or `-1` with probability `1 / 2 ^ r` each, and else `0`. -/
def step {B : Type} [Fintype B] (τ : B → ZMod 2) : ℤ := (if τ = 0 then 1 else 0) - if τ = 1 then 1 else 0

/-- The law of `δ_m`, a sum of `m` independent steps. -/
def walk (B : Type) [Fintype B] (m : ℕ) : Law ℤ := law fun τ : Fin m → B → ZMod 2 => ∑ i, step (τ i)

/-! ## For the corollaries -/

/-- The matrix of the symplectic form `f(z + z') + f(z) + f(z') + f(0)` of a quadratic polynomial. -/
def symplecticMatrix [DecidableEq V] (f : (V → ZMod 2) → ZMod 2) : Matrix V V (ZMod 2) :=
  .of fun i j => f (Pi.single i 1 + Pi.single j 1) + f (Pi.single i 1) + f (Pi.single j 1) + f 0

/-- A sum of `m` products of `r` sums of `m` variables. It has two layers of parities. -/
def sumProductSum (m r : ℕ) (x : Fin m × Fin r × Fin m → Bool) : Bool := toBool (∑ i, ∏ j, ∑ t, ofBool (x (i, j, t)))

/-- Of any two gates on a path, at least one is an AND or OR gate. So a path has at most one parity gate. A NOT gate counts
as an AND of one argument. -/
def OneParityLayer (C : Circuit V Unit) : Prop :=
  ∀ i j, Relation.TransGen (fun i j => ∃ a, C.arg j a = .gate i) i j → GateSet.andOr (C.gate i) ∨ GateSet.andOr (C.gate j)

end AC0OfParities
