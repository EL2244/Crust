import Shared.Cryptography.Definitions.Queries
import Shared.Cryptography.Definitions.Feistel

/-!
# Feistel networks with random round functions

A block is a pair of words from two finite groups `G` and `H`, which the paper calls G₀ and G₁. They need not be commutative
or of the same order. A cipher with a secret key is a random bijection, that is, a `Law (A ≃ B)`.
-/

noncomputable section
namespace LubyRackoffSix
open Cryptography

variable {G H A B C ι V : Type}

/-! ## The networks -/

/-- One round takes the block `(x₀, x₁)` to `(x₁, x₀ · f x₁)`. -/
def oneRound [Group G] (f : H → G) : G × H ≃ H × G where
  toFun x := (x.2, x.1 * f x.2)
  invFun y := (y.2 * (f y.1)⁻¹, y.1)
  left_inv x := by simp
  right_inv y := by simp

/-- `μ ≫ ν` applies a bijection drawn from `μ`, and then an independent one drawn from `ν`. -/
def andThen (μ : Law (A ≃ B)) (ν : Law (B ≃ C)) : Law (A ≃ C) := μ.bind fun π => ν.map fun σ => π.trans σ

@[inherit_doc] scoped infixl:70 " ≫ " => andThen

/-- The composition of `k` independent copies of a cipher. -/
def cascade (μ : Law (A ≃ A)) : ℕ → Law (A ≃ A)
  | 0 => Law.pure (Equiv.refl A)
  | k + 1 => cascade μ k ≫ μ

section
variable (G H) [Group G] [Group H] [Fintype G] [Fintype H]

/-- One round with a uniformly random round function. -/
def randomRound : Law (G × H ≃ H × G) := law fun f : H → G => oneRound f

/-- Four rounds with independent random round functions. -/
def Ψ₄ : Law (G × H ≃ G × H) := randomRound G H ≫ randomRound H G ≫ randomRound G H ≫ randomRound H G

/-- Five rounds. -/
def Ψ₅ : Law (G × H ≃ H × G) := Ψ₄ G H ≫ randomRound G H

/-- Six rounds. -/
def Ψ₆ : Law (G × H ≃ G × H) := Ψ₅ G H ≫ randomRound H G

/-- Seven rounds. -/
def Ψ₇ : Law (G × H ≃ H × G) := Ψ₆ G H ≫ randomRound G H

/-- The paper's `N`: the number of values of the smaller half of a block. -/
def halfSize : ℕ := min (Fintype.card G) (Fintype.card H)

/-- A uniformly random bijection of the type that an odd number of rounds gives. -/
def uniformBijection : Law (G × H ≃ H × G) :=
  haveI : Nonempty (G × H ≃ H × G) := ⟨Equiv.prodComm G H⟩
  unif (G × H ≃ H × G)

end

/-! ## What the attacker is given -/

/-- Chosen plaintexts: an oracle for the cipher alone. -/
def forwardOracle (μ : Law (A ≃ B)) : Law (A → B) := μ.map fun π x => π x

/-- Chosen plaintexts and ciphertexts: an oracle for the cipher and its inverse. -/
def twoWayOracle (μ : Law (A ≃ A)) : Law (Bool × A → A) := μ.map bothWays

/-- Every user in `U` has an independent instance of the cipher, and a query names a user, a direction and a block. -/
def multiUserOracle (U : Type) [Finite U] (μ : Law (A ≃ A)) : Law (U × Bool × A → A) :=
  (μ.iid U).map fun π query => bothWays (π query.1) query.2

/-- Known plaintexts: `q` uniform, pairwise distinct inputs together with their outputs. It is used for `q ≤ |A|`. -/
def knownPlaintexts [Finite A] [Nonempty A] (q : ℕ) (μ : Law (A → B)) : Law (Fin q → A × B) :=
  ((unif (Fin q → A)).cond Function.Injective).bind fun x => μ.map fun F i => (x i, F (x i))

/-! ## Transcripts -/

/-- The probability that the cipher maps `x i` to `y i` for every `i`. -/
def transcriptProb (μ : Law (A ≃ B)) (x : ι → A) (y : ι → B) : ℝ := μ.pr fun π => ∀ i, π (x i) = y i

/-- The number of ordered pairs of distinct queries that agree in `v`. -/
def agreements (v : ι → V) : ℕ := Nat.card {p : ι × ι // p.1 ≠ p.2 ∧ v p.1 = v p.2}

/-- The number `T = min(T₁, T₆*) + min(T₁*, T₆)` of equation (5.1), for inputs `(x₀, x₁)` and outputs `(x₆, x₇)`. -/
def alikePairs [Group G] [Group H] (x y : ι → G × H) : ℕ :=
  let x₀ i := (x i).1; let x₁ i := (x i).2; let x₆ i := (y i).1; let x₇ i := (y i).2
  min (agreements x₁) (agreements fun i => (x₆ i, (x₁ i)⁻¹ * x₇ i)) +
    min (agreements fun i => (x₁ i, (x₆ i)⁻¹ * x₀ i)) (agreements x₆)

/-- The collision pattern of a list of words: the partition of the queries in which `i` and `j` are together if `v i = v j`. -/
abbrev pattern (v : ι → V) : Setoid ι := Setoid.ker v

end LubyRackoffSix
