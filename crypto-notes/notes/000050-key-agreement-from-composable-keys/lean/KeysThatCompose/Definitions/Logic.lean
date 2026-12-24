import KeysThatCompose.Definitions.Groups

/-!
# The logic of cosets

A group `G` acts on blocks, `x` is a public block, and `H 0, H 1, …` is a public list of subgroups. The statements of
the logic say that two encryptions of `x` lie in the same orbit of one of these subgroups. Since keys act on the left,
every product is the reverse of the one in the paper's Table 2.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Cryptography

/-! ## Formulas -/

/-- The literal `(i, z₀, z₁)` says that `z₀ • x` and `z₁ • x` lie in the same orbit of `H i`. -/
abbrev Literal (G : Type) : Type := ℕ × G × G

inductive Formula (G : Type) : Type
  | lit (P : Literal G)
  | and (A B : Formula G)
  | or (A B : Formula G)

scoped infixr:65 " ⋏ " => Formula.and
scoped infixr:60 " ⋎ " => Formula.or

variable {G X : Type}

/-- The formula is true if the literals in `T` are. -/
def Formula.Holds (T : Literal G → Prop) : Formula G → Prop
  | .lit P => T P
  | A ⋏ B => A.Holds T ∧ B.Holds T
  | A ⋎ B => A.Holds T ∨ B.Holds T

/-- The members of a disjunction, however it is bracketed. -/
def Formula.disjuncts : Formula G → List (Formula G)
  | A ⋎ B => A.disjuncts ++ B.disjuncts
  | A => [A]

/-! ## Derivations -/

section
variable [Group G] (H : ℕ → Subgroup G)
open Formula (lit)
open Subgroup (normalizer)
open scoped commutatorElement

/-- The rules of Table 2. `Rule H r A B` says that `B` follows from `A` by a rule that takes `r` rounds. -/
inductive Rule : ℕ → Formula G → Formula G → Prop
  | same {A} : Rule 0 A A
  | reorderAnd {A B} : Rule 0 (A ⋏ B) (B ⋏ A)
  | reorderOr {A B} : Rule 0 (A ⋎ B) (B ⋎ A)
  | regroupAnd {A B C} : Rule 0 ((A ⋏ B) ⋏ C) (A ⋏ (B ⋏ C))
  | regroupOr {A B C} : Rule 0 ((A ⋎ B) ⋎ C) (A ⋎ (B ⋎ C))
  | drop {A B} : Rule 0 (A ⋏ B) A
  | copy {A} : Rule 0 A (A ⋏ A)
  | weaken {A B} : Rule 0 A (A ⋎ B)
  | reflexive {A i z} : Rule 0 A (A ⋏ lit (i, z, z))
  | swap {i z₀ z₁} : Rule 0 (lit (i, z₀, z₁)) (lit (i, z₁, z₀))
  /-- Both sides are encrypted under `g`, and may then be replaced by other members of their cosets. -/
  | shift {i j z₀ z₁ z₀' z₁'} (g : G) : (∀ h ∈ H i, g * h * g⁻¹ ∈ H j) →
      z₀' * (g * z₀)⁻¹ ∈ H j → z₁' * (g * z₁)⁻¹ ∈ H j → Rule 0 (lit (i, z₀, z₁)) (lit (j, z₀', z₁'))
  | contract {A} : Rule 1 (A ⋎ A) A
  | distribute {A B B'} : B'.disjuncts = B.disjuncts.map (A ⋏ ·) → Rule 1 (A ⋏ B) B'
  | chain {i z₀ z₁ z₂} : Rule 1 (lit (i, z₀, z₁) ⋏ lit (i, z₁, z₂)) (lit (i, z₀, z₂))
  /-- `H i` is the disjoint union of the cosets `H j * t`, for `t` in `T`. -/
  | refine {i j z B} (T : List G) : (∀ h, h ∈ H i ↔ ∃ t ∈ T, h * t⁻¹ ∈ H j) → T.Pairwise (fun t t' => t * t'⁻¹ ∉ H j) →
      B.disjuncts = T.map (fun t => lit (j, 1, t * z)) → Rule 1 (lit (i, 1, z)) B
  /-- The keys that fix `x` are closed under conjugation. -/
  | conjugate {i j c w} : H i ≤ normalizer (H j) → c ∈ normalizer (H j) → (∀ g ∈ H i, ⁅g, w⁆ ∈ H j) →
      Rule 2 (lit (i, 1, c) ⋏ lit (j, 1, w)) (lit (j, 1, c⁻¹ * w * c))
  /-- They are closed under commutators. -/
  | commutator {i j k t c} : H k ≤ H i ⊓ H j → H i ⊔ H j ≤ normalizer (H k) → t ∈ normalizer (H k) →
      c ∈ normalizer (H k) → (∀ u ∈ H i, ∀ v ∈ H j, ⁅u, v⁆ ∈ H k) → (∀ g ∈ H i ⊔ H j, ⁅g, t⁆ ∈ H k ∧ ⁅g, c⁆ ∈ H k) →
      Rule 3 (lit (i, 1, t) ⋏ lit (j, 1, c)) (lit (k, 1, c⁻¹ * t * c * t⁻¹))

/-- One line follows from another in `r` rounds. Rules may be applied at many places of the line at once. -/
inductive Step (r : ℕ) : Formula G → Formula G → Prop
  | rule {s A B} : Rule H s A B → s ≤ r → Step r A B
  | inAnd {A B A' B'} : Step r A A' → Step r B B' → Step r (A ⋏ B) (A' ⋏ B')
  | inOr {A B A' B'} : Step r A A' → Step r B B' → Step r (A ⋎ B) (A' ⋎ B')

/-- `Derives H A lines B`: the `lines`, each with the number of rounds that it takes, lead from `A` to `B`. -/
def Derives : Formula G → List (ℕ × Formula G) → Formula G → Prop
  | A, [], B => A = B
  | A, (r, A') :: lines, B => Step H r A A' ∧ Derives A' lines B

/-- The number of rounds of a derivation. -/
def rounds (lines : List (ℕ × Formula G)) : ℕ := (lines.map Prod.fst).sum

/-! ## Being true and looking true -/

variable [MulAction G X]

/-- The two sides of the literal lie in one orbit of its subgroup. -/
def IsTrue (x : X) : Literal G → Prop
  | (i, z₀, z₁) => ∃ h ∈ H i, h • z₀ • x = z₁ • x

/-- A public block `x` from `ν`, together with `z • x` masked by a uniform element of `K`. -/
def masked [Finite G] (ν : Law X) (K : Subgroup G) (z : G) : Law (X × X) :=
  ν.bind fun x => law fun h : K => (x, (h : G) • z • x)

/-- No circuit of size `S` tells the two sides of the literal apart, once they are masked. -/
def LooksTrue [Finite G] [Bits X] (ν : Law X) (S : ℕ) (ε : ℝ) : Literal G → Prop
  | (i, z₀, z₁) => masked ν (H i) z₀ ≈[S, ε] masked ν (H i) z₁

/-- The `test` tells the two sides of the literal apart, however they are masked. -/
def Refutes (test : X → Bool) (x : X) : Literal G → Prop
  | (i, z₀, z₁) => ∀ h ∈ H i, test (h • z₀ • x) = false ∧ test (h • z₁ • x) = true

end

/-! ## Writing formulas down -/

/-- A formula is written down as its tree. -/
def Formula.code [Coded G] : Formula G → Complexity.Tree
  | .lit P => .node (enc (0 : ℕ)) (enc P)
  | A ⋏ B => .node (enc (1 : ℕ)) (.node A.code B.code)
  | A ⋎ B => .node (enc (2 : ℕ)) (.node A.code B.code)

instance [Coded G] : Coded (Formula G) where
  enc := Formula.code
  enc_injective A := by
    induction A <;> intro B <;> cases B <;> simp [Formula.code, enc_injective.eq_iff] <;> tauto

end KeysThatCompose.Logic
