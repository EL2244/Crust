import Shared.Complexity.Definitions.Oracle
import Shared.Cryptography.Definitions.Attackers

/-!
# Primitives and black-box reductions

The framework of Reingold, Trevisan and Vadhan, as Couteau, Farshim and Mahmoody use it (Section 7 of the paper).
All machines are Turing machines without advice.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

/-! ## Oracle machines -/

/-- The objects of type `Ω` can serve as oracles: `ask O q` is the answer of `O` to the query `q`. Several functions are
offered as one by `Sum.map`. -/
class Oracle (Ω : Type) : Type 1 where
  {Query Answer : Type}
  [codedQuery : Coded Query]
  [codedAnswer : Coded Answer]
  ask : Ω → Query → Answer

export Oracle (Query Answer ask)
attribute [instance_reducible, instance] Oracle.codedQuery Oracle.codedAnswer

section
variable {Ω Ω' α : Type} [Oracle Ω] [Oracle Ω'] [Coded α] {Θ : α → Type} [∀ a, Oracle (Θ a)]

/-- A query to a pair of oracles says which of the two it is for. -/
instance : Oracle (Ω × Ω') := ⟨fun O => Sum.map (ask O.1) (ask O.2)⟩

/-- A query to a family of oracles says which member it is for. A security parameter is written in unary. -/
instance : Oracle (∀ a, Θ a) := ⟨fun O (q : Σ a, Query (Θ a)) => (⟨q.1, ask (O q.1) q.2⟩ : Σ a, Answer (Θ a))⟩

/-- One deterministic polynomial-time machine, given any oracle `O`, answers the queries to `F O`. The number and the
lengths of its own queries are polynomial in its input, and it is also given the time to read the answers. -/
def BlackBox (F : Ω → Ω') : Prop :=
  ∃ M : OracleAlgorithm (Query Ω') (Query Ω) (Answer Ω) (Answer Ω'), M.IsPolyTime ∧ ∀ O, M.run (ask O) = ask (F O)

/-- The same for a probabilistic machine. Given the parameter `a`, it flips polynomially many coins, which it keeps from
one query to the next. The law of the object that it then presents is `A O a`. -/
def BlackBoxPPT (A : Ω → ∀ a, Law (Θ a)) : Prop :=
  ∃ (coins : α → ℕ) (F : Ω → ∀ a, Str (coins a) → Θ a), PolyTime coins ∧ BlackBox F ∧ ∀ O a, A O a = law (F O a)

end

/-! ## Primitives -/

/-- A cryptographic primitive. -/
structure Primitive : Type 1 where
  /-- The collections of functions that have the right syntax. They need not be computable. -/
  Candidate : Type
  /-- Which of them are implementations. -/
  Implements : Candidate → Prop
  /-- The deterministic adversaries at each security parameter. A randomized adversary is a law on these. -/
  Adversary : ℕ → Type
  /-- `Breaks x A d` says that the adversary `A` breaks `x`, and does so with success probability `n⁻ᵈ`. -/
  Breaks : Candidate → (∀ n, Law (Adversary n)) → ℕ → Prop
  [candidate : Oracle Candidate]
  [adversary : ∀ n, Oracle (Adversary n)]

attribute [instance] Primitive.candidate Primitive.adversary

/-- The joint primitive `(P, Q)`. To break it is to break either component. -/
abbrev Primitive.joint (P Q : Primitive) : Primitive where
  Candidate := P.Candidate × Q.Candidate
  Implements x := P.Implements x.1 ∧ Q.Implements x.2
  Adversary n := P.Adversary n × Q.Adversary n
  Breaks x A d := P.Breaks x.1 (fun n => (A n).map Prod.fst) d ∨ Q.Breaks x.2 (fun n => (A n).map Prod.snd) d

/-- No probabilistic polynomial-time machine with the oracle `O` breaks `x`. -/
def Primitive.SecureRelativeTo (P : Primitive) {Ω : Type} [Oracle Ω] (O : Ω) (x : P.Candidate) : Prop :=
  ∀ A : Ω → ∀ n, Law (P.Adversary n), BlackBoxPPT A → ∀ d, ¬P.Breaks x (A O) d

/-! ## Reductions

A reduction of `P` to `Q` builds `P` from `Q`. It consists of a construction `C` and a proof of its security. -/

section
variable (P Q : Primitive) (C : Q.Candidate → P.Candidate)

/-- `C` is an efficient oracle machine that turns implementations of `Q` into implementations of `P`. -/
def IsConstruction : Prop := BlackBox C ∧ ∀ x, Q.Implements x → P.Implements (C x)

/-- A parameter-aware fully black-box proof. A machine `S`, with oracles for `x` and for any function `A` that breaks
`C x`, breaks `x`. There may be a different machine for each success probability `n⁻ᵈ`. -/
def HasBlackBoxProof : Prop :=
  ∀ d, ∃ S : Q.Candidate × (∀ n, P.Adversary n) → ∀ n, Law (Q.Adversary n), BlackBoxPPT S ∧
    ∀ x A, Q.Implements x → P.Breaks (C x) (fun n => .pure (A n)) d → ∃ d', Q.Breaks x (S (x, A)) d'

/-- The same with a single machine, which is given `nᵈ` in unary along with `n`. Definition 7.3 of the paper lies
between these two. We prove our positive result for this one, and our negative result for the other. -/
def HasSingleBlackBoxProof : Prop :=
  ∃ S : Q.Candidate × (∀ n, P.Adversary n) → ∀ p : ℕ × ℕ, Law (Q.Adversary p.1), BlackBoxPPT S ∧
    ∀ d x A, Q.Implements x → P.Breaks (C x) (fun n => .pure (A n)) d →
      ∃ d', Q.Breaks x (fun n => S (x, A) (n, n ^ d)) d'

/-- `C x` is secure against efficient adversaries with the oracle `x`, provided that `x` is. -/
def PreservesSecurityOf (x : Q.Candidate) : Prop := Q.SecureRelativeTo x x → P.SecureRelativeTo x (C x)

/-- There is a parameter-aware fully black-box reduction of `P` to `Q`. -/
def ParameterAwareFullyBlackBox : Prop := ∃ C, IsConstruction P Q C ∧ HasBlackBoxProof P Q C

/-- There is a semi-black-box reduction of `P` to `Q`. -/
def SemiBlackBox : Prop := ∃ C, IsConstruction P Q C ∧ ∀ x, Q.Implements x → PreservesSecurityOf P Q C x

/-- There is a ∀∃-semi-black-box reduction of `P` to `Q`: the construction may depend on the implementation. -/
def ForallExistsSemiBlackBox : Prop :=
  ∀ x, Q.Implements x → ∃ C, BlackBox C ∧ P.Implements (C x) ∧ PreservesSecurityOf P Q C x

end

/-- `Q` is `[X → Y]` black-box useless for `P` in the presence of the primitives `𝒵`: whichever of them gives `P`
together with `Q`, by a reduction of type `X`, also gives `P` alone, by a reduction of type `Y`. -/
def Useless (X Y : Primitive → Primitive → Prop) (Q P : Primitive) (𝒵 : Set Primitive) : Prop :=
  ∀ Z ∈ 𝒵, X P (Q.joint Z) → Y P Z

end OneWayHelp
