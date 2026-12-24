import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Probability.Gaussian.Definitions

/-!
# The problems and the assumptions

LPN, LWE, the discrete Gaussian and one-wayness are those of the shared library. Attackers are Boolean circuits, and
`Polynomially` says that circuits of size `n ^ c` have advantage at most `1 / n ^ c`, for every `c` and all large `n`.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Filter Matrix

/-! ## Noisy equations

In each problem the matrix and the secret are uniform, and the attacker has to tell any polynomial number of samples
from uniform ones. -/

/-- LPN in dimension `k` with noise rate `k ^ (-φ)` is hard. -/
def LPNHard (φ : ℝ) : Prop := DecisionLPN Polynomially fun k => (k : ℝ) ^ (-φ)

/-- LWE in dimension `n` with modulus `q n` and width `s n` is hard. An error `v` has probability proportional to
`exp (-v² / 2s²)`. -/
def LWEHard (q : ℕ → ℕ) [∀ n, NeZero (q n)] (s : ℕ → ℝ) : Prop :=
  Polynomially fun n S ε => ∀ m ≤ S, (lwe (q n) n m (discreteGaussianMod (q n) (s n))).DecisionHard S ε

/-- `m` samples of learning with rounding from `q` to `p` in dimension `n`: the pair `(A, ⌊A x · p / q⌋)`. -/
def lwr (q p : ℕ) [NeZero q] (n m : ℕ) : Law (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod p)) := do
  let A ← unif (Matrix (Fin m) (Fin n) (ZMod q))
  let x ← unif (Fin n → ZMod q)
  return (A, fun i => (((A *ᵥ x) i).val * p / q : ℕ))

/-- Learning with rounding in dimension `n` from the modulus `q n` to `p n` is hard. -/
def LWRHard (q p : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, NeZero (p n)] : Prop :=
  Polynomially fun n S ε => ∀ m ≤ S, Pseudorandom (lwr (q n) (p n) n m) S ε

/-! ## The further assumptions

Theorem 1.2 assumes `OneWayFunctionExists Subexponentially`, from the shared library. -/

/-- For some `θ > 0`, no circuit of size `2 ^ k ^ θ` finds the secret of LPN with noise rate `k ^ (-φ)` from `8 k`
samples more than half the time. -/
def SubexponentialLPN (φ : ℝ) : Prop := ∃ θ : ℝ, 0 < θ ∧
  ∀ᶠ k : ℕ in atTop, (lpn k (8 * k) ((k : ℝ) ^ (-φ))).SearchHard ⌊(2 : ℝ) ^ (k : ℝ) ^ θ⌋₊ (1 / 2)

/-- A Turing machine computes some function of `ℓ` bits in space `O(ℓ)` and time `T ℓ = 2 ^ o(ℓ)`, and no circuit of
size `2 ^ Ω(ℓ)` inverts it more than half the time. The circuit is shown the output followed by blanks. -/
def LinearSpaceOneWay : Prop :=
  ∃ (M : TuringMachine) (f : ∀ ℓ, (Fin ℓ → Bool) → List Bool) (a : ℝ) (b : ℕ) (T : ℕ → ℕ),
    0 < a ∧ Tendsto (fun ℓ : ℕ => Real.logb 2 (T ℓ) / ℓ) atTop (nhds 0) ∧
    (∀ᶠ ℓ in atTop, ∀ x, M.Outputs (List.ofFn x) (f ℓ x) (T ℓ) ∧ M.UsesSpace (List.ofFn x) (b * ℓ)) ∧
    ∀ᶠ ℓ : ℕ in atTop, OneWay (fun x (i : Fin (T ℓ)) => (f ℓ x)[i.val]?) ⌊(2 : ℝ) ^ (a * ℓ)⌋₊ (1 / 2)

/-! ## Weak one-wayness (Definition 14.1)

The proofs need less of the one-way function. It may be non-uniform and drawn from a public family, and it need only be
hard to invert on a small fraction of the inputs, for one length in each interval `[m, 2 m]`. Only the last two
statements use this section. -/

/-- A step of a program with `S` one-bit registers sets one register to a function of two registers. If the step is
marked, the new bit is also output. -/
structure Step (S : ℕ) where
  (target left right : Fin S)
  op : F2 → F2 → F2
  marked : Bool

/-- A step is shown to an attacker as the tuple of its fields. -/
instance {S : ℕ} : Bits (Step S) where
  Idx := Idx (Fin S × Fin S × Fin S × (F2 → F2 → F2) × Bool)
  bit i s := bit i (s.target, s.left, s.right, s.op, s.marked)

/-- What a step does to the registers. -/
def Step.apply {S : ℕ} (s : Step S) (reg : Str S) : Str S :=
  Function.update reg s.target (s.op (reg s.left) (reg s.right))

/-- A straight-line program with `S` registers and `τ` steps. -/
abbrev Program (S τ : ℕ) : Type := Fin τ → Step S

variable {S τ ℓ : ℕ}

/-- The registers after `t` steps. At the start the input `σ` is in the first registers, and the others are 0. -/
def Program.registers (f : Program S τ) (σ : Str ℓ) : ℕ → Str S
  | 0 => fun r => if h : r.val < ℓ then σ ⟨r, h⟩ else 0
  | t + 1 => if h : t < τ then (f ⟨t, h⟩).apply (f.registers σ t) else f.registers σ t

/-- The output has the bit written by each marked step, and 0 for the other steps. -/
def Program.output (f : Program S τ) (σ : Str ℓ) : Str τ :=
  fun t => if (f t).marked then f.registers σ (t + 1) (f t).target else 0

/-- The length `ℓ` is *good* if some distribution of public programs on `ℓ` bits, within the given space and time, is
weakly one-way: for some `h ≥ hardness`, every circuit of size `2 ^ h` fails to invert with probability at least
`2 ^ (-h / 100)`. The paper has 200 for 100, which asks more. -/
def GoodLength (ℓ : ℕ) (hardness space time : ℝ) : Prop :=
  ∃ (h : ℝ) (S τ : ℕ) (programs : Law (Program S τ)), hardness ≤ h ∧ ℓ ≤ S ∧ S ≤ space ∧ τ ≤ time ∧
    OneWayFamily programs (fun f (σ : Str ℓ) => f.output σ) ⌊(2 : ℝ) ^ h⌋₊ (1 - (2 : ℝ) ^ (-h / 100))

/-- The paper's `OneWay(λ, S, τ)`: for all large `m` there is a good length between `m` and `2 m`. -/
def OneWayWith (hardness space time : ℕ → ℝ) : Prop :=
  ∀ᶠ m in atTop, ∃ ℓ, m ≤ ℓ ∧ ℓ ≤ 2 * m ∧ GoodLength ℓ (hardness ℓ) (space ℓ) (time ℓ)

/-- A subexponentially hard one-way function exists, in the weak sense above. -/
def WeakSubexponentialOneWay : Prop :=
  ∃ α β : ℝ, 0 < α ∧ OneWayWith (fun ℓ => (ℓ : ℝ) ^ α) (fun ℓ => (ℓ : ℝ) ^ β) fun ℓ => (ℓ : ℝ) ^ β

/-- Some function of `ℓ` bits takes space `O(ℓ)` and time `2 ^ o(ℓ)`, and is one-way in the weak sense above for
circuits of size `2 ^ Ω(ℓ)`. -/
def WeakLinearSpaceOneWay : Prop :=
  ∃ (a b : ℝ) (o : ℕ → ℝ), 0 < a ∧ Tendsto o atTop (nhds 0) ∧
    OneWayWith (fun ℓ => a * ℓ) (fun ℓ => b * ℓ) fun ℓ => (2 : ℝ) ^ (o ℓ * ℓ)

end LpnToLwe
