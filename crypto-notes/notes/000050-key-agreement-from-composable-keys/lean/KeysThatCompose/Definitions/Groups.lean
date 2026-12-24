import KeysThatCompose.Definitions

/-! # Keys from other groups -/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography

/-- The parties can compute in the groups `G n`. -/
structure EfficientGroups (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Coded (G n)] : Prop where
  short : ∃ c, ∀ n (g : G n), codeLength g ≤ n ^ c + c
  mul : Efficient fun n (p : G n × G n) => p.1 * p.2
  inv : Efficient fun n (g : G n) => g⁻¹

/-- The parties can draw a uniform element, called a *mask*, from each of the subgroups `H n 0, H n 1, …`. They need not
be able to recognize these subgroups. -/
def DrawableMasks {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)]
    (H : ∀ n, ℕ → Subgroup (G n)) : Prop :=
  Drawable fun p : ℕ × ℕ => law fun h : H p.1 p.2 => (h : G p.1)

end KeysThatCompose
