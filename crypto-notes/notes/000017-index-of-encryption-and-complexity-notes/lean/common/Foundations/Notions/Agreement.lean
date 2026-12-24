import Foundations.Notions.Statement

/-! # Sub-exponentially secure function families and non-uniform NC¹ -/

noncomputable section
namespace Notions
open Crypto Fin Filter

/-- There is a `q` such that, for all large `n`, the truth table under a uniform key is indistinguishable
from uniform at size `2 ^ n ^ (1 / q)` (circuits read it at fixed places). -/
def SubexponentiallySecure (F : Family) : Prop :=
  ∃ q, ∀ᶠ n in atTop, ∀ m, m ^ q ≤ n →
    Indistinguishable (fun k : Bits (Fin n) => fun x : Bits (Fin n) => F n (append k x)) id (2 ^ m)

/-- `F` is computed by the threshold formulas `φ n`, full trees of fan-in `m n` and depth `d n`, of
polynomial size. -/
def SmallFormulas (F : Family) {m d : ℕ → ℕ} (φ : ∀ n, Threshold (Fin (n + n)) (m n) (d n)) : Prop :=
  (∃ c, ∀ n, (m n + 2) ^ d n ≤ poly c n) ∧ ∀ n z, F n z = (φ n).val z

/-- Membership in non-uniform NC¹. -/
def InNC1 (F : Family) : Prop := ∃ m d φ, SmallFormulas F (m := m) (d := d) φ

end Notions
