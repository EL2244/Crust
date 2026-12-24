import SymmetricActions.FalseSymmetry
import Shared.Complexity.Definitions.Bits
import Shared.Complexity.PolyTime.Calculus.Coded

/-! # Formulas and derivations (Section 8.1)

A formula is a linear secret-sharing scheme whose shares are held under claims. The rules of the paper come down to four
things that Bob can do to his shares in one round, which are the fields of `Round`. (The rule "conjugate" is not needed.) One
formula follows from another in a step if these four turn any sharing under the one into a sharing under the other. -/

noncomputable section
namespace SymmetricActions
open Complexity

variable {n : ℕ} {M M' : Type} [AddCommGroup M] [Module F2 M] [AddCommGroup M'] [Module F2 M']

/-- A variable has a name. If it also has a claim, then it is a share that is held under this claim. -/
abbrev Var (n : ℕ) : Type := Tree × Option (Claim n)

/-- The variable that stands for the secret. -/
def Var.secret : Var n := (.nil, none)

/-- A formula is a list of equations, each of which says that some variables add up to zero. -/
abbrev Formula (n : ℕ) : Type := List (List (Var n))

/-- The formula with one share, which equals the secret and is held under `ρ`. -/
def Formula.claim (ρ : Claim n) : Formula n := [[.secret, (.nil, some ρ)]]

/-- `c` solves the equations. -/
def Formula.IsSharing (A : Formula n) (c : Var n → M) : Prop := ∀ q ∈ A, (q.map c).sum = 0

/-- Suppose that the quantities held under each claim `ρ` are those in `J ρ`. Then `s` is held under the formula `A` if
all the shares of some sharing of `s` are held. -/
def Formula.Carries (A : Formula n) (J : Claim n → Submodule F2 M) (s : M) : Prop :=
  ∃ c : Var n → M, A.IsSharing c ∧ c .secret = s ∧ ∀ t ρ, c (t, some ρ) ∈ J ρ

open Classical in
/-- Some sharing of 1 vanishes outside the claims in `Λ` (Definition 8.2). -/
def Formula.SatisfiedBy (A : Formula n) (Λ : Claim n → Prop) : Prop :=
  A.Carries (fun ρ => if Λ ρ then ⊤ else ⊥) (1 : F2)

/-- What Bob holds after a round (`K`), in terms of what he held before it (`J`). The quantities after the round are
products of those before. They are bits, so `mul s s` stands for `s` itself. -/
structure Round (J : Claim n → Submodule F2 M) (K : Claim n → Submodule F2 M') where
  mul : M →+ M →+ M'
  comm : ∀ s t, mul s t = mul t s
  /-- A share may be multiplied by any other quantity (the rules "linear", "distribute" and "merge"), and its claim may be
  weakened (the rule "widen"). -/
  scale : ∀ ρ τ : Claim n, τ ⊆ ρ → ∀ s ∈ J ρ, ∀ t, mul s t ∈ K τ
  /-- The identity is a symmetry (the rule "trivial"). -/
  identity : ∀ τ : Claim n, (∀ p q, (p, q) ∈ τ → p = q) → ∀ s, mul s s ∈ K τ
  /-- So is the quotient of two symmetries (the rules "invert" and "multiply"). -/
  quotient : ∀ ρ ρ' τ : Claim n, (∀ p q, (p, q) ∈ τ → ∃ o, (o, p) ∈ ρ ∧ (o, q) ∈ ρ') →
    ∀ s ∈ J ρ, s ∈ J ρ' → mul s s ∈ K τ
  /-- A symmetry sends the point `v` somewhere (the rule "refine"). -/
  extend : ∀ ρ v, ∀ s ∈ J ρ, ∃ t : Fin n → M', ∑ p, t p = mul s s ∧ ∀ p, t p ∈ K (insert (v, p) ρ)

/-- `B` follows from `A` in one round. -/
def Step (A B : Formula n) : Prop :=
  ∀ (M M' : Type) [AddCommGroup M] [Module F2 M] [AddCommGroup M'] [Module F2 M'] (J : Claim n → Submodule F2 M)
    (K : Claim n → Submodule F2 M') (r : Round J K) (s : M), A.Carries J s → B.Carries K (r.mul s s)

/-- For every value `a` of the parameters there is a derivation of `B a` from `A a`, and its lines can be written down in
polynomial time from the code `e a` (Definition 8.3). Its length and size are then polynomial too. -/
def Derives {α : Type} (e : α → Tree) {n : α → ℕ} (A B : ∀ a, Formula (n a)) : Prop :=
  ∃ (length : α → ℕ) (line : ∀ a, ℕ → Formula (n a)),
    PTime e length ∧ PTime (ext e fun _ => ℕ) (fun p => line p.1 p.2) ∧
    ∀ a, line a 0 = A a ∧ (∀ i, Step (line a i) (line a (i + 1))) ∧ ∀ i, length a ≤ i → line a i = B a

end SymmetricActions
