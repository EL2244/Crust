import Shared.Cryptography.Definitions.Algorithms
import Shared.Cryptography.Definitions.Queries

/-!
# One-way functions, hash functions and pseudorandomness

Each notion here is a security property at one length, against circuits of size `S`. That the function is itself
efficient is a separate claim, and so are stretch and the length of keys. A size below the cost of the function itself
says little, since a circuit needs a gate for each output bit that it does not copy.
-/

noncomputable section
namespace Cryptography
open Complexity

variable {K K' X Y : Type}

/-! ## One-wayness and collisions -/

/-- No circuit of size `S` finds a preimage of `f x`, for uniform `x`, with probability above `ε`. -/
def OneWay [Bits X] [Bits Y] [Finite X] [Nonempty X] (f : X → Y) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Y → X, HasCirc A S → ((unif X).pr fun x => f (A (f x)) = f x) ≤ ε

/-- The same for a function `f k` whose index `k` is drawn from `keys` and made public. -/
def OneWayFamily [Bits K] [Bits X] [Bits Y] [Finite X] [Nonempty X] (keys : Law K) (f : K → X → Y) (S : ℕ) (ε : ℝ) :
    Prop :=
  ∀ A : K × Y → X, HasCirc A S → (keys.ex fun k => (unif X).pr fun x => f k (A (k, f k x)) = f k x) ≤ ε

/-- Some function on `n`-bit strings is computable in polynomial time and one-way at the level `L`. The parameter of the
level is the length of the input. -/
def OneWayFunctionExists (L : Level) : Prop :=
  ∃ (m : ℕ → ℕ) (f : ∀ n, Str n → Str (m n)), Efficient f ∧ L fun n => OneWay (f n)

/-- Given `k`, no circuit of size `S` finds a collision of `h k` with probability above `ε`. That `h k` shrinks its input
is a separate claim. -/
def CollisionResistant [Bits K] [Bits X] (keys : Law K) (h : K → X → Y) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : K → X × X, HasCirc A S → (keys.pr fun k => (A k).1 ≠ (A k).2 ∧ h k (A k).1 = h k (A k).2) ≤ ε

/-- Some efficient keyed function shrinks its input by one bit and is collision resistant at the level `L`. -/
def CollisionResistantHashExists (L : Level) : Prop :=
  ∃ (k m : ℕ → ℕ) (keys : ∀ n, Law (Str (k n))) (h : ∀ n, Str (k n) → Str (m n + 1) → Str (m n)),
    PolyTime m ∧ Samplable keys ∧ Efficient (fun n => Function.uncurry (h n)) ∧ L fun n => CollisionResistant (keys n) (h n)

/-! ## Generators -/

/-- `μ` looks uniform. A generator `G` is secure if `Pseudorandom (law G) S ε`. If `Y` is a type of functions, the attacker reads
a table at fixed places; adaptive queries are in `PRF`. -/
def Pseudorandom [Bits Y] [Finite Y] [Nonempty Y] (μ : Law Y) (S : ℕ) (ε : ℝ) : Prop := μ ≈[S, ε] unif Y

/-- Some generator doubles the length of its seed in polynomial time and is secure at the level `L`. -/
def GeneratorExists (L : Level) : Prop :=
  ∃ G : ∀ n, Str n → Str n × Str n, Efficient G ∧ L fun n => Pseudorandom (law (G n))

/-! ## Keyed functions

The key is uniform in `K`. -/

/-- `q` independent uniform inputs, each with its value under `f`. -/
def examples [Finite X] [Nonempty X] (q : ℕ) (f : X → Y) : Law (Fin q → X × Y) :=
  law fun (x : Fin q → X) i => (x i, f (x i))

section
variable [Finite K] [Nonempty K] [Bits X] [Finite X] [Bits Y] [Finite Y] [Nonempty Y]

/-- A pseudorandom function: an oracle for `F k` looks like an oracle for a uniform function. -/
def PRF (F : K → X → Y) (S : ℕ) (ε : ℝ) : Prop := OracleIndist S ε (law F) (unif (X → Y))

/-- A weak pseudorandom function: `q` random examples of `F k` look like those of a uniform function. -/
def WeakPRF [Nonempty X] (F : K → X → Y) (q S : ℕ) (ε : ℝ) : Prop :=
  (law F).bind (examples q) ≈[S, ε] (unif (X → Y)).bind (examples q)

/-- A pseudorandom permutation: an oracle for `E k` looks like an oracle for a uniform permutation. -/
def PRP (E : K → Equiv.Perm X) (S : ℕ) (ε : ℝ) : Prop :=
  OracleIndist S ε (law fun k => ⇑(E k)) (law fun π : Equiv.Perm X => ⇑π)

/-- A strong pseudorandom permutation: the attacker may also query the inverse. -/
def StrongPRP (E : K → Equiv.Perm X) (S : ℕ) (ε : ℝ) : Prop :=
  OracleIndist S ε (law fun k => bothWays (E k)) (idealPermutation X)

end

/-- Some function with keys, inputs and outputs of `n` bits is computable in polynomial time and pseudorandom at the
level `L`. -/
def PRFExists (L : Level) : Prop :=
  ∃ F : ∀ n, Str n → Str n → Str n, Efficient (fun n => Function.uncurry (F n)) ∧ L fun n => PRF (F n)

/-- A keyed function whose key can be punctured at a point `x`. The punctured key still gives all the other values. -/
structure Puncturable (K K' X Y : Type) where
  eval : K → X → Y
  puncture : K → X → K'
  evalPunctured : K' → X → Y
  correct : ∀ k x x', x' ≠ x → evalPunctured (puncture k x) x' = eval k x'

/-- For every `x`, the value at `x` looks uniform to the holder of the key punctured at `x`. -/
def Puncturable.Secure [Finite K] [Nonempty K] [Bits K'] [Bits Y] [Finite Y] [Nonempty Y] (F : Puncturable K K' X Y)
    (S : ℕ) (ε : ℝ) : Prop :=
  ∀ x, PseudorandomGiven (law fun k => (F.puncture k x, F.eval k x)) S ε

end Cryptography
