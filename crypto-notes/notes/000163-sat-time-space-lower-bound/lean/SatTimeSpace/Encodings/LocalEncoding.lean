import SatTimeSpace.Definitions.RAM
import SatTimeSpace.LocalReduction.Constraints
/-!
# The problem xSAT₀, and its encodings

The slowdown produces pairs of 3-CNF formulas with 2^λ clauses over 2^λ variables, exactly one of
which is satisfiable. The lower bound holds for every problem in which such pairs can be written down
so that each bit depends on one clause. Here and elsewhere `la` is the paper's λ.
-/
namespace SatTimeSpace

/-- An instance of xSAT₀. The two formulas are `F true` and `F false`, and `F b` is the satisfiable
one. -/
structure PairInstance (la : ℕ) (F : Bool → ℕ → Clause) (b : Bool) : Prop where
  below : ∀ b i, (F b i).Below la
  satisfiable : Satisfiable (F b) la
  unsatisfiable : ¬ Satisfiable (F (!b)) la

/-- Local reductions from xSAT₀ (Definition 6.2) in which each bit depends on one clause. One
procedure serves a whole family of problems `A i`, such as SAT in all formats, given a code for `i`.
That is why one ε will serve them all. -/
structure LocalEncoding {ι : Type} (A : ι → Problem) where
  code : ι → Tree
  /-- The instance for a pair of formulas with 2^la clauses. -/
  text : ι → ℕ → (Bool → ℕ → Clause) → List Bool
  /-- Its length, which depends only on the code and `la`. -/
  len : Tree × Unary → ℕ
  /-- The formula and the clause on which a given bit depends. -/
  ask : Tree × Unary → ℕ → Bool × ℕ
  /-- The bit, from that clause. -/
  read : Tree × Unary → ℕ → Clause → Bool
  len_pt : PolyTime len
  ask_pt : PolyTime2 ask
  read_pt : PolyTime3 read
  le_len : ∀ i la, la ≤ len (code i, ⟨la⟩)
  len_le : ∀ i, ∃ K, ∀ la, len (code i, ⟨la⟩) ≤ 2 ^ la * (la + 2) ^ K
  correct : ∀ i {la F b}, PairInstance la F b → A i (text i la F) b
  length_text : ∀ i {la F b}, PairInstance la F b → (text i la F).length = len (code i, ⟨la⟩)
  read_text : ∀ i {la F b}, PairInstance la F b → ∀ j,
    (text i la F).getD j false = read (code i, ⟨la⟩) j (Function.uncurry F (ask (code i, ⟨la⟩) j))

end SatTimeSpace
