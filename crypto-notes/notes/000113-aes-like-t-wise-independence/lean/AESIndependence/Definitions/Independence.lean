import Shared.Probability.Definitions

/-!
# Almost t-wise independence

A cipher with a random key is a random function on blocks, `E : Law (V → V)`. It is compared with a uniform permutation
on `t` distinct inputs at a time.
-/

noncomputable section
namespace AESIndependence
open Equiv Function

variable {V : Type} [Fintype V] {t : ℕ}

/-! ## Closeness to a uniform permutation -/

/-- A uniformly random permutation of the blocks. -/
def uniformPermutation (V : Type) [Fintype V] : Law (V → V) := law fun π : Perm V => ⇑π

/-- The probability that `E` sends the inputs `x` to the outputs `y`. -/
def sends (E : Law (V → V)) (x y : Fin t → V) : ℝ := E.pr fun e => ∀ i, e (x i) = y i

/-- **Definition 7.1.** `E` is pointwise `ε`-close to `t`-wise independent: the probability that it sends `t` given
distinct inputs to `t` given distinct outputs is within a factor `1 ± ε` of that for a uniform permutation. -/
def PointwiseClose (E : Law (V → V)) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ x y : Fin t → V, Injective x → Injective y →
    |sends E x y - sends (uniformPermutation V) x y| ≤ ε * sends (uniformPermutation V) x y

/-! ## The bias -/

/-- A bias is a function with mean zero on the tuples of `t` distinct blocks. -/
def IsBias (f : (Fin t → V) → ℝ) : Prop := (∀ x, ¬Injective x → f x = 0) ∧ ∑ x, f x = 0

/-- **Definition 7.2.** The transition operator of `E` takes the bias of the inputs to that of the outputs. -/
def transition (E : Law (V → V)) (f : (Fin t → V) → ℝ) (y : Fin t → V) : ℝ := ∑ x, f x * sends E x y

/-- `E` multiplies the Euclidean length of every bias by at most `c`. -/
def ShrinksBias (E : Law (V → V)) (t : ℕ) (c : ℝ) : Prop :=
  ∀ f : (Fin t → V) → ℝ, IsBias f → √(∑ y, transition E f y ^ 2) ≤ c * √(∑ x, f x ^ 2)

/-! ## Ciphers with independent round keys -/

variable [AddCommGroup V]

/-- The addition of a key. -/
def addKey (u : V) : Perm V := Equiv.addRight u

/-- The cipher with the `r` public rounds `π 0, …, π (r - 1)`. It adds one key at the start and one after each round. -/
def keyAlternating (π : ℕ → Perm V) : (r : ℕ) → (keys : Fin (r + 1) → V) → Perm V
  | 0, keys => addKey (keys 0)
  | r + 1, keys => addKey (keys (Fin.last _)) * π r * keyAlternating π r (Fin.init keys)

/-- The same cipher when its `r + 1` keys are independent and uniform. -/
def withRandomKeys (π : ℕ → Perm V) (r : ℕ) : Law (V → V) := law fun keys => ⇑(keyAlternating π r keys)

end AESIndependence
