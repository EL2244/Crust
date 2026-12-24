import QuantumMerkle.Tree.Planted

/-! # An execution with the transcript first (Section 5.5)

To use an adversary matrix, Eve's input must be fixed while the tables are still random. A frame, the paper's `ξ`, is all that
is fixed. Where the paper takes the first solution in a random order, a frame has a rule that chooses a tuple in each table. -/

noncomputable section
namespace QuantumMerkle.Setup
variable {ℓ : ℕ} (S : Setup ℓ)

/-- The names of the puzzles: `some i` for an inner one and `none` for the outer one. -/
abbrev Index : Type := Option (S.Position (depth ℓ))

/-- A table for each puzzle: the paper's `ω`. -/
abbrev Tables : Type := S.Index → S.Table (depth ℓ)

structure Frame where
  targets : S.Index → Targets S.Label (depth ℓ)
  /-- The maker's tuple, as a function of the table. -/
  choice : S.Index → S.Table (depth ℓ) → S.Tuple (depth ℓ)
  tags : S.Index → Entry ℓ
  /-- The values of the oracle that play no role: the paper's `G`. -/
  rest : S.Point → Entry ℓ

namespace Frame
variable {S} (ξ : S.Frame)

/-- The law `μ_ξ`: the tables are independent, and each is planted for its targets. -/
def tables : Law S.Tables := Law.pi fun i => S.planted (ξ.targets i)

/-- `C` is the maker's solution of puzzle `i`, with its entries. -/
def IsMakers (ω : S.Tables) (i : S.Index) (C : S.Candidate (depth ℓ)) : Prop :=
  C = S.restrict (ω i) (ξ.choice i (ω i)) ∧ S.targetsOf C = ξ.targets i

open Classical in
/-- The oracle `H[ξ, ω, K]`. The key of an inner puzzle is an entry of the outer table, and the outer key is `K`. -/
def oracle (ω : S.Tables) (K : Entry ℓ) : S.Point → Entry ℓ
  | .table i p => ω (some i) p
  | .tag i C => if ξ.IsMakers ω i C then ξ.tags i else ξ.rest (.tag i C)
  | .key i C => if ξ.IsMakers ω i C then i.elim K (ω none) else ξ.rest (.key i C)

end Frame
end QuantumMerkle.Setup
