import Shared.Cryptography.Definitions.Pseudorandomness

/-! # Efficient puncturable functions, and puncturing at several points -/

noncomputable section
namespace Cryptography
open Complexity

/-- A keyed function whose key can be punctured at `t` points. The punctured key still gives all the other values. -/
structure MultiPuncturable (t : ℕ) (K K' X Y : Type) where
  eval : K → X → Y
  puncture : K → (Fin t → X) → K'
  evalPunctured : K' → X → Y
  correct : ∀ k p x, (∀ a, p a ≠ x) → evalPunctured (puncture k p) x = eval k x

/-- The values at any `t` distinct points look uniform to the holder of the key punctured there. -/
def MultiPuncturable.Secure {t : ℕ} {K K' X Y : Type} [Finite K] [Nonempty K] [Bits K'] [Bits Y] [Finite Y] [Nonempty Y]
    (F : MultiPuncturable t K K' X Y) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ p, Function.Injective p → PseudorandomGiven (law fun k => (F.puncture k p, fun a => F.eval k (p a))) S ε

variable {K K' X Y : ℕ → Type} [∀ n, Coded (K n)] [∀ n, Coded (K' n)] [∀ n, Coded (X n)] [∀ n, Coded (Y n)]

/-- All three algorithms run in polynomial time. -/
structure Puncturable.IsEfficient (F : ∀ n, Puncturable (K n) (K' n) (X n) (Y n)) : Prop where
  eval : Efficient fun n => Function.uncurry (F n).eval
  puncture : Efficient fun n => Function.uncurry (F n).puncture
  evalPunctured : Efficient fun n => Function.uncurry (F n).evalPunctured

/-- All three algorithms run in polynomial time. -/
structure MultiPuncturable.IsEfficient {t : ℕ → ℕ} (F : ∀ n, MultiPuncturable (t n) (K n) (K' n) (X n) (Y n)) : Prop where
  eval : Efficient fun n => Function.uncurry (F n).eval
  puncture : Efficient fun n => Function.uncurry (F n).puncture
  evalPunctured : Efficient fun n => Function.uncurry (F n).evalPunctured

end Cryptography
