import Foundations.Prob.Hiding
import Foundations.Program.Nodes

/-! Security and complexity of function families. -/

noncomputable section

namespace Pke

/-- A function family, taking the key and then the address. -/
abbrev Family : Type := (n : ℕ) → (Fin n → F2) → (Fin n → F2) → F2

/-- Exponential security: for all large `n`, pseudorandomness against size `2 ^ (n / q)` with advantage the
reciprocal of that size. -/
def ExpSecure (F : Family) (q : ℕ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, Pseudorandom (2 ^ (n / q)) (1 / 2 ^ (n / q)) (F n)

/-- For every `n`, the family has threshold circuits of depth `d` and size `n ^ c + c`, as a function of
key and address. -/
def ThrFamily (F : Family) (d c : ℕ) : Prop :=
  ∀ n, HasThr (fun p : (Fin n → F2) × (Fin n → F2) => F n p.1 p.2) d (n ^ c + c)

/-- For all large `n`, the family has programs of size `n ^ c`, as a function of key and address. -/
def ProgFamily (F : Family) (c : ℕ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, HasProg (fun p : (Fin n → F2) × (Fin n → F2) => F n p.1 p.2) (n ^ c)

end Pke
