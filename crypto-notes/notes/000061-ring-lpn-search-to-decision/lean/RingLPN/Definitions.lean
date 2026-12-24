import Mathlib
import Shared.Cryptography.Definitions.Algorithms

/-!
# Ring-LPN, and algorithms that call a distinguisher

This is the vocabulary of the statements (Sections 4, 8 and 9 of the paper). From the shared library come finite
probability distributions (`Law`), the `advantage` of a test, and polynomial time on a Turing machine (`PolyTime`,
`Efficient`, `PPT`). Machines receive natural numbers in unary and functions as tables.
-/

noncomputable section
namespace RingLPN
open Asymptotics Complexity Cryptography Filter

/-- The logarithm to base 2. -/
def lg (n : ℕ) : ℝ := Real.logb 2 n

instance (n : Nat.Primes) : NeZero (n : ℕ) := ⟨n.2.ne_zero⟩
instance : Coded Nat.Primes := .comap _ Nat.Primes.coe_nat_injective

/-! ## The ring -/

/-- The ring `F₂[X] / (Xⁿ - 1)`, which is the group algebra of `ℤ / n`. The coefficient of `X ^ j` in `x` is `x.coeff j`. -/
abbrev R (n : ℕ) : Type := AddMonoidAlgebra F2 (ZMod n)

variable {n ℓ : ℕ} [NeZero n]

/-- The element with a given table of coefficients. Machines read and write that table. -/
def R.ofTable : (ZMod n → F2) ≃ R n := (AddMonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite).symm

instance : Fintype (R n) := .ofEquiv _ R.ofTable
instance : Coded (R n) := .comap R.ofTable.symm R.ofTable.symm.injective

/-- `Φ = 1 + X + ⋯ + Xⁿ⁻¹`. -/
def Φ : R n := R.ofTable fun _ => 1

/-- The number of coefficients that are one. -/
def R.weight (x : R n) : ℕ := hammingNorm x.coeff

/-- The value `x(1)`. -/
def R.parity (x : R n) : F2 := ∑ j, x.coeff j

/-- The remainder on division by `Φ`: if `x` has the term `Xⁿ⁻¹`, add `Φ`. -/
def R.modΦ (x : R n) : R n := x + x.coeff (-1) • Φ

/-- Errors of expected weight `w`: each position has an error independently with probability `w / n`. -/
def expectedWeight (n : ℕ) [NeZero n] (w : ℝ) : Law (R n) := (bernoulliBits (ZMod n) (w / n)).map R.ofTable

/-- Errors of exact weight `w`, for `w ≤ n`: a uniform element of that weight. -/
def exactWeight (n : ℕ) [NeZero n] (w : ℕ) : Law (R n) := (unif (R n)).cond (·.weight = w)

/-! ## The decision and search problems (Definition 4.1) -/

/-- A tuple of `ℓ` pairs of ring elements. -/
abbrev Samples (n ℓ : ℕ) : Type := Fin ℓ → R n × R n

/-- The sample `(a, a s + e)`, with a uniform multiplier `a` and an error `e` from `ψ`. -/
def sample (ψ : Law (R n)) (s : R n) : Law (R n × R n) := (unif (R n)).bind fun a => ψ.map fun e => (a, a * s + e)

/-- `ℓ` independent samples with the same secret. -/
def samples (ℓ : ℕ) (ψ : Law (R n)) (s : R n) : Law (Samples n ℓ) := (sample ψ s).iid (Fin ℓ)

/-- A distinguisher is given by the law of its answer on each input. Nothing is asked of its running time, and it may be
quantum. -/
abbrev Distinguisher (n ℓ : ℕ) : Type := Samples n ℓ → Law F2

/-- The advantage of `D` in telling samples with a uniform secret and errors from `ψ` from uniform pairs. -/
def decisionAdvantage (D : Distinguisher n ℓ) (ψ : Law (R n)) : ℝ :=
  advantage D ((unif (R n)).bind (samples ℓ ψ)) (unif (Samples n ℓ))

/-- From samples with errors from `ψ`, the algorithm `A` recovers every secret with probability at least `p`. -/
def Recovers (A : Samples n ℓ → Law (R n)) (ψ : Law (R n)) (p : ℝ) : Prop :=
  ∀ s, p ≤ ((samples ℓ ψ s).bind A).pr (· = s)

/-! ## The problems modulo `Φ` (Section 8) -/

/-- The samples modulo `Φ`. -/
def reduce (S : Samples n ℓ) : Samples n ℓ := fun i => ((S i).1.modΦ, (S i).2.modΦ)

/-- The advantage of a distinguisher that is shown its input only modulo `Φ`. -/
def advantageModΦ (D : Distinguisher n ℓ) (ψ : Law (R n)) : ℝ := decisionAdvantage (fun S => D (reduce S)) ψ

/-- From samples modulo `Φ`, the algorithm `A` recovers every secret modulo `Φ` with probability at least `p`. -/
def RecoversModΦ (A : Samples n ℓ → Law (R n)) (ψ : Law (R n)) (p : ℝ) : Prop :=
  ∀ s, p ≤ ((samples ℓ ψ s).bind fun S => A (reduce S)).pr (· = s.modΦ)

/-! ## Sparse secrets, and the decision problems of HQC (Section 9) -/

/-- The advantage in normal form, where the secret is distributed like an error. -/
def normalAdvantage (D : Distinguisher n ℓ) (ψ : Law (R n)) : ℝ :=
  advantage D (ψ.bind (samples ℓ ψ)) (unif (Samples n ℓ))

/-- A uniform element of parity `β`. -/
def withParity (n : ℕ) [NeZero n] (β : F2) : Law (R n) := (unif (R n)).cond (·.parity = β)

/-- Samples of HQC's form. The secret and the errors have weight `w`, and the `i`-th multiplier has parity `β i`. -/
def hqcSamples (n : ℕ) [NeZero n] (w : ℕ) (β : Fin ℓ → F2) : Law (Samples n ℓ) :=
  (exactWeight n w).bind fun s => Law.pi fun i =>
    (withParity n (β i)).bind fun a => (exactWeight n w).map fun e => (a, a * s + e)

/-- Uniform pairs with the parities that those samples have. -/
def hqcPairs (n : ℕ) [NeZero n] (w : ℕ) (β : Fin ℓ → F2) : Law (Samples n ℓ) :=
  Law.pi fun i => (withParity n (β i)).prod (withParity n (β i * w + w))

/-- Two samples, with the right-hand side of the second cut down to its first `t` coefficients. -/
def truncate {n : ℕ} (t : ℕ) (S : Samples n 2) : (R n × R n) × R n × Str t :=
  (S 0, (S 1).1, fun j => (S 1).2.coeff j.val)

/-- Two uniform pairs with HQC's parities, but with `t` uniform bits for the second right-hand side. -/
def hqcTruncatedPairs (n : ℕ) [NeZero n] (w t : ℕ) (β : Fin 2 → F2) : Law ((R n × R n) × R n × Str t) :=
  ((withParity n (β 0)).prod (withParity n (β 0 * w + w))).prod ((withParity n (β 1)).prod (unif (Str t)))

/-! ## Probabilistic polynomial time with an oracle

This is the shared library's `OracleAlgorithm`, with coins and with an oracle whose answers are random. -/

/-- A probabilistic algorithm with inputs in `X` and outputs in `Y`, which may put questions in `Q` to an oracle. In each
step it receives one bit, which is a fair coin or an answer of the oracle. It is described by what it does next, as a
function of its input and of the bits received so far. -/
structure OracleProgram (X Q Y : Type) where
  /-- The number of steps. -/
  steps : ℕ
  /-- The next step: `none` tosses a coin, and `some q` asks the question `q`. -/
  next : X → List F2 → Option Q
  /-- The output after the last step. -/
  output : X → List F2 → Y

namespace OracleProgram

/-- The bits received in the first `k` steps. Every call to the oracle `D` is made with fresh randomness. -/
def history {X Q Y : Type} (W : OracleProgram X Q Y) (D : Q → Law F2) (x : X) : ℕ → Law (List F2)
  | 0 => .pure []
  | k + 1 => (W.history D x k).bind fun h => ((W.next x h).elim (unif F2) D).map fun b => h ++ [b]

/-- The law of the output on the input `x`, with the oracle `D`. -/
def run {X Q Y : Type} (W : OracleProgram X Q Y) (D : Q → Law F2) (x : X) : Law Y :=
  (W.history D x W.steps).map (W.output x)

/-- The programs `W a` are one polynomial-time algorithm, which receives the parameters `a`. The number of steps is computed
in unary, so it is polynomial in the length of `a`. -/
structure IsEfficient {α : Type} [Coded α] {X Q Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Q a)] [∀ a, Coded (Y a)]
    (W : ∀ a, OracleProgram (X a) (Q a) (Y a)) : Prop where
  steps : PolyTime fun a => (W a).steps
  next : Efficient fun a (p : X a × List F2) => (W a).next p.1 p.2
  output : Efficient fun a (p : X a × List F2) => (W a).output p.1 p.2

end OracleProgram

/-! ## Hardness (Section 9)

The prime `n` ranges over the set `N`. In the first two problems the errors have expected weight `w n`, and there are
polynomially many samples. -/

/-- Every polynomial-time distinguisher has negligible advantage, as `n` grows in `N`. -/
def DecisionHard (N : Set Nat.Primes) (w : ℕ → ℝ) : Prop :=
  ∀ (ℓ : Nat.Primes → ℕ) (D : ∀ n : Nat.Primes, Distinguisher n (ℓ n)), PolyTime ℓ → PPT D →
    SuperpolynomialDecay (cofinite ⊓ 𝓟 N) (fun n => (n : ℝ)) fun n => decisionAdvantage (D n) (expectedWeight n (w n))

/-- No polynomial-time algorithm recovers the secret with probability at least `2 / 3` for infinitely many `n`. -/
def SearchHard (N : Set Nat.Primes) (w : ℕ → ℝ) : Prop :=
  ∀ (ℓ : Nat.Primes → ℕ) (A : ∀ n : Nat.Primes, Samples n (ℓ n) → Law (R n)), PolyTime ℓ → PPT A →
    {n ∈ N | Recovers (A n) (expectedWeight n (w n)) (2 / 3)}.Finite

/-- Every polynomial-time distinguisher has negligible advantage on `ℓ` samples of HQC's form, with parities `β n`. -/
def HQCHard {ℓ : ℕ} (N : Set Nat.Primes) (w : ℕ → ℕ) (β : ℕ → Fin ℓ → F2) : Prop :=
  ∀ D : ∀ n : Nat.Primes, Distinguisher n ℓ, PPT D → SuperpolynomialDecay (cofinite ⊓ 𝓟 N) (fun n => (n : ℝ)) fun n =>
    advantage (D n) (hqcSamples n (w n) (β n)) (hqcPairs n (w n) (β n))

/-- Search is hard for `M` samples modulo `Φ` with exactly `v n` errors. -/
def ExactSearchHard (N : Set Nat.Primes) (M : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ A : ∀ n : Nat.Primes, Samples n M → Law (R n), PPT A →
    {n ∈ N | RecoversModΦ (A n) (exactWeight n (v n)) (2 / 3)}.Finite

end RingLPN
