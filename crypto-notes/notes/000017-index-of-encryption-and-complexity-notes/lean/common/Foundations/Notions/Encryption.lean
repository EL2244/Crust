import Foundations.Notions.Agreement

/-! # Pseudorandom functions secure at size `2 ^ n ^ δ` -/

noncomputable section
namespace Notions
open Crypto Fin Filter

/-- For all large `n`, the truth table under a uniform key is indistinguishable from uniform at size
`2 ^ n ^ δ`. -/
def Family.Secure (F : Family) (δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Indistinguishable (fun k : Bits (Fin n) => fun x : Bits (Fin n) => F n (append k x)) id
    (2 ^ ⌊(n : ℝ) ^ δ⌋₊)

end Notions
