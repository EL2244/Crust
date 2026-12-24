import RandomWiring.Definitions.Basic

/-!
# The conditions on the S-box and the matrix

These conditions do not involve the block length. A *node* is one column in one round. Its *ports* are the inputs and
outputs of its matrix, and the S-boxes sit on the wires between the nodes.
-/

noncomputable section
namespace RandomWiring

variable {F : Type} [Words F] {a : ℕ} (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F)

/-- All square submatrices are nonsingular. -/
def IsMDS : Prop := ∀ (k : ℕ) (rows columns : Fin k ↪ Fin a), (M.submatrix rows columns).det ≠ 0

/-! ## Trees of nodes -/

/-- An input (`inl`) or an output (`inr`) of a node. -/
abbrev Port (a : ℕ) : Type := Fin a ⊕ Fin a

/-- The words at the ports of a node whose inputs are `z`. -/
def codeword (z : Fin a → F) : Port a → F := Sum.elim z (M.mulVec z)

/-- Port number `i` of the kind opposite to that of `q`. -/
def opposite (q : Port a) (i : Fin a) : Port a := q.elim (fun _ => .inr i) fun _ => .inl i

/-- If the port `q` has the word `x`, and its wire has the key word `κ`, then this is the word at the other end. -/
def across (κ : F) (q : Port a) (x : F) : F := q.elim (fun _ => S.symm x + κ) fun _ => S (x + κ)

/-- The trees of a given radius, which is at least 1. In `attach`, each port `q` of the root node has a wire with the
key word `key q` to the port `opposite q (far q)` of the root node of `subtree q`. `Tree.Extends` takes one port as the
*root port*, and ignores what is attached to it. -/
inductive Tree (F : Type) (a : ℕ) : ℕ → Type
  | node : Tree F a 1
  | attach {t : ℕ} (key : Port a → F) (far : Port a → Fin a) (subtree : Port a → Tree F a t) : Tree F a (t + 1)

/-- The family `σ` of words at the port `p` extends to a family of codewords whose words at each other port `q` satisfy
`P q`. -/
def NodeExtends {Ω : Type} (p : Port a) (σ : Ω → F) (P : Port a → (Ω → F) → Prop) : Prop :=
  ∃ z : Ω → Fin a → F, (∀ x, codeword M (z x) p = σ x) ∧ ∀ q, q ≠ p → P q fun x => codeword M (z x) q

/-- The family `σ` of words at the root port `p` extends to a family of configurations of the tree, one for each element
of `Ω`, whose words at each leaf port satisfy `leaf`. -/
def Tree.Extends {Ω : Type} (leaf : (Ω → F) → Prop) : {t : ℕ} → Tree F a t → Port a → (Ω → F) → Prop
  | _, .node, p, σ => NodeExtends M p σ fun _ => leaf
  | _, .attach key far subtree, p, σ => NodeExtends M p σ fun q τ =>
      Tree.Extends leaf (subtree q) (opposite q (far q)) fun x => across S (key q) q (τ x)

/-- The four words split into two pairs of equal words. -/
def Paired (σ : Fin 4 → F) : Prop := σ 0 = σ 1 ∧ σ 2 = σ 3 ∨ σ 0 = σ 2 ∧ σ 1 = σ 3 ∨ σ 0 = σ 3 ∧ σ 1 = σ 2

/-- The condition (Quartets): for some positive radius, any four words at the root of any tree extend to four
configurations that are paired at every leaf. -/
def Quartets : Prop := ∃ t, ∀ (T : Tree F a (t + 1)) (p : Port a) (σ : Fin 4 → F), T.Extends S M Paired p σ

/-! ## Admissible pairs -/

/-- The standing assumptions on the dimensions and the matrix, and the paper's four conditions. The permutation
`Equiv.addRight d` is the translation `x ↦ x + d`. -/
structure Admissible : Prop where
  three_le : 3 ≤ a
  three_le_width : 3 ≤ width F
  mds : IsMDS M
  nonReciprocal : ∃ i j, M i j * M⁻¹ j i ≠ 1
  /-- A map `g` is affine over the bits if `g (x + y) = g x + g y + g 0` for all `x` and `y`. -/
  nonAffine : ∀ d : F, d ≠ 0 → let g := S * Equiv.addRight d * S⁻¹; ∃ x y, g (x + y) ≠ g x + g y + g 0
  alternating : Subgroup.closure (Set.range Equiv.addRight ∪ Set.range fun d => S * Equiv.addRight d * S⁻¹) =
    alternatingGroup F
  quartets : Quartets S M

/-! ## Two finite conditions that imply the last of these -/

/-- The span of two words over the field with two elements. -/
def plane (α β : F) : Set F := {0, α, β, α + β}

/-- A node passes the plane `V` at its port `p` on to the plane `V'` across the wire at its port `q`: two codewords span
`V` at `p`, one of them vanishes at each port other than `p` and `q`, and the S-box, or its inverse if `q` is an input,
maps a coset of their span at `q` onto a coset of `V'`. Since a nonzero codeword vanishes at fewer than `a` ports, this
splits the other ports as in Definition 16.1(b). -/
def PassesOn (p : Port a) (V : Set F) (q : Port a) (V' : Set F) : Prop :=
  ∃ z z', V = plane (codeword M z p) (codeword M z' p) ∧
    (∀ r, r ≠ p → r ≠ q → codeword M z r = 0 ∨ codeword M z' r = 0) ∧
    ∃ u u', (fun x => across S 0 q (u + x) + u') '' plane (codeword M z q) (codeword M z' q) = V'

/-- The condition (Planes): starting from the lines, and going backwards along `PassesOn`, one reaches every plane at
every port. -/
def Planes : Prop :=
  ∀ 𝒱 : Port a → Set (Set F), (∀ p α, {0, α} ∈ 𝒱 p) →
    (∀ p V q, q ≠ p → (∀ i, ∃ V' ∈ 𝒱 (opposite q i), PassesOn S M p V q V') → V ∈ 𝒱 p) → ∀ p α β, plane α β ∈ 𝒱 p

/-- The condition (Zero-sum): for every port `p`, word `δ ≠ 0` and shifts `κ`, some four codewords have the words
`0, 0, 0, δ` at `p`, and at every other port their words sum to zero after the shift and the S-box, or its inverse at an
input. -/
def ZeroSum : Prop :=
  ∀ (p : Port a) (δ : F) (κ : Port a → F), δ ≠ 0 →
    NodeExtends M p ![0, 0, 0, δ] fun q τ => ∑ i, across S 0 q (τ i + κ q) = 0

end RandomWiring
