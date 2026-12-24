import TwoWeak.Definitions.Circuits
import Shared.LinearAlgebra.Definitions.Growth
import Shared.Quantum.Definitions.Efficient

/-!
# Pseudorandom families

These are the asymptotic notions of Section 8.1. The security parameter, which the paper calls λ, is `κ`. Machines read and
write natural numbers in unary, so `PolyTime n` says that `n κ` is polynomially bounded and computable in time poly(κ).
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Equiv Matrix Shared Shared.Quantum
variable {Name : Type} {G : ℕ → Type}

/-- `f ≲ g` says that `f κ ≤ g κ + negl(κ)`. -/
def AtMostUpToNegligible (f g : ℕ → ℝ) : Prop := ∃ δ, Negligible δ ∧ ∀ κ, f κ ≤ g κ + δ κ

@[inherit_doc] scoped infix:50 " ≲ " => AtMostUpToNegligible

/-- The block length `n` is computable, and `n = ω(log κ)`. -/
structure IsBlockLength (n : ℕ → ℕ) : Prop where
  polyTime : PolyTime n
  large : Superpolynomial fun κ => 2 ^ n κ

/-- The standing assumptions on the block length `n`, the number `m` of factors and the advantage `ε` against one factor. -/
structure Parameters (n m : ℕ → ℕ) (ε : ℕ → ℝ) : Prop where
  blockLength : IsBlockLength n
  m_polyTime : PolyTime m
  m_pos : ∀ κ, 1 ≤ m κ
  ε_nonneg : ∀ κ, 0 ≤ ε κ
  ε_le_one : ∀ κ, ε κ ≤ 1

/-! ## Keyed families -/

/-- A family assigns a member to each key. Keys are drawn uniformly. In the paper they are the bit strings of some length; here
they may also be tuples of such strings, or other data that a machine can draw with fair coins. -/
structure Family (G : ℕ → Type) : Type 1 where
  Key : ℕ → Type
  [finite : ∀ κ, Finite (Key κ)]
  [nonempty : ∀ κ, Nonempty (Key κ)]
  [coded : ∀ κ, Coded (Key κ)]
  member : ∀ κ, Key κ → G κ

attribute [instance] Family.finite Family.nonempty Family.coded

namespace Family
variable {n ℓ : ℕ → ℕ}

/-- The product of `m` independently keyed permutations or unitaries. -/
@[reducible] def product [∀ κ, Group (G κ)] (F : Family G) (m : ℕ → ℕ) : Family G where
  Key κ := Fin (m κ) → F.Key κ
  member κ K := (List.ofFn fun j => F.member κ (K j)).prod

/-- The XOR of `m` independently keyed functions. -/
@[reducible] def xor (F : Family fun κ => Block (n κ) → Block (ℓ κ)) (m : ℕ → ℕ) : Family fun κ => Block (n κ) → Block (ℓ κ) where
  Key κ := Fin (m κ) → F.Key κ
  member κ K := ∑ j, F.member κ (K j)

/-- A function with a whitening key at its input. -/
@[reducible] def whitenInput (F : Family fun κ => Block (n κ) → Block (ℓ κ)) : Family fun κ => Block (n κ) → Block (ℓ κ) where
  Key κ := Block (n κ) × F.Key κ
  member κ K := withOffset K.1 (F.member κ K.2)

/-- A permutation with a whitening key at each end. -/
@[reducible] def whitenEnds (F : Family fun κ => Perm (Block (n κ))) : Family fun κ => Perm (Block (n κ)) where
  Key κ := (Block (n κ) × Block (n κ)) × F.Key κ
  member κ K := withOffsets K.1.1 K.1.2 (F.member κ K.2)

end Family

/-! ## Efficient families -/

/-- Up to an error `δ`, the circuit `V` applies `U` to its first `a` qubits. The other `b` are ancillas, which start in |0⟩ and
may be left in any state `χ`. The error is negligible exactly if the error in diamond norm is (see `Sanity`). -/
def ImplementsWithin {a b : ℕ} (δ : ℝ) (V : Op (Block (a + b))) (U : Op (Block a)) : Prop :=
  ∃ χ, IsState χ ∧ ∀ ψ, IsState ψ → ‖V *ᵥ (tensor ψ zeros ∘ halves) - tensor (U *ᵥ ψ) χ ∘ halves‖₂ ≤ δ

/-- A key can be drawn in polynomial time. From a key, a polynomial-time machine writes a circuit for each oracle of the member.
The circuits consist of NOT, CNOT, Toffoli, Hadamard and T gates, and may have a negligible error. -/
structure Family.IsEfficient (F : Family G) (A : ∀ κ, Access Name (G κ)) : Prop where
  keys : Samplable fun κ => unif (F.Key κ)
  circuits : ∀ a : Name, ∃ (ancillas : ℕ → ℕ) (code : ∀ κ, F.Key κ → List (ℕ × List ℕ)) (δ : ℕ → ℝ),
    PolyTime ancillas ∧ Efficient code ∧ Negligible δ ∧ ∀ κ K,
      ImplementsWithin (δ κ) (codeOp numberedGate ((A κ).arity a + ancillas κ) (code κ K)) ((A κ).oracle (F.member κ K) a)

/-! ## Efficient distinguishers -/

/-- A program names an oracle for a unitary by two numbers. -/
instance : Coded UnitaryOracle := .comap (fun a => (a.form.ctorIdx, a.controls)) <| by
  rintro ⟨f, c⟩ ⟨f', c'⟩ h
  cases f <;> cases f' <;> simp_all [Form.ctorIdx]

inductive Setting
  | uniform
  | nonUniform

variable [Coded Name]

/-- `p κ g` is the probability with which an efficient distinguisher accepts `g`. A uniform distinguisher is a quantum
polynomial-time algorithm with oracle gates. A non-uniform one is a circuit of polynomial size with quantum advice. -/
def IsEfficientTest (A : ∀ κ, Access Name (G κ)) : Setting → (∀ κ, G κ → ℝ) → Prop
  | .uniform, p => ∃ P : QProgram Name ℕ fun _ => Bool, P.IsPolyTime ∧
      ∀ κ g, p κ g = P.prob (fun a => ⟨(A κ).arity a, (A κ).oracle g a⟩) κ (· = true)
  | .nonUniform, p => ∃ s, PolyBounded s ∧ ∀ κ, (A κ).IsTest (s κ) (s κ) (p κ)

/-- `p` is the verdict of an efficient distinguisher of the simplest kind. It is deterministic, and its queries are classical,
forward and non-adaptive. -/
def IsClassicalTest (n ℓ : ℕ → ℕ) (p : ∀ κ, (Block (n κ) → Block (ℓ κ)) → ℝ) : Prop :=
  ∃ (queries : ∀ κ, List (Block (n κ))) (accepts : ∀ κ, List (Block (ℓ κ)) → Bool), PolyTime queries ∧ Efficient accepts ∧
    ∀ κ f, p κ f = if accepts κ ((queries κ).map f) then 1 else 0

namespace Family
variable (F : Family G) (A : ∀ κ, Access Name (G κ))

/-- The advantage of a distinguisher against a randomly keyed member, as a function of the security parameter. -/
def advantage (p : ∀ κ, G κ → ℝ) (κ : ℕ) : ℝ := (A κ).advantage (law (F.member κ)) (p κ)

/-- **Definition 8.3.** The family is efficient, and every efficient distinguisher has advantage at most `ε + negl`. -/
structure IsPseudorandom (setting : Setting) (ε : ℕ → ℝ) : Prop where
  efficient : F.IsEfficient A
  secure : ∀ p, IsEfficientTest A setting p → F.advantage A p ≲ ε

/-- `p` is an efficient distinguisher with advantage at least `ε - negl`. -/
structure IsDistinguishedBy (setting : Setting) (p : ∀ κ, G κ → ℝ) (ε : ℕ → ℝ) : Prop where
  efficient : IsEfficientTest A setting p
  successful : ε ≲ F.advantage A p

end Family

end TwoWeak
