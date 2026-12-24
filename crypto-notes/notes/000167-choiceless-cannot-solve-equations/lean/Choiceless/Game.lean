import Choiceless.Model.Objects
/-!
# The bijective pebble game on objects

Definitions 7.1 and 7.2. The game is played on `𝔄[D]` and `𝔄'[D']`, where `𝔄[D]` is a set `D` of objects with
membership, the set of atoms and the relations of `𝔄`. `Transfer.lean` wins the game, and `Runs.lean` shows that a
program cannot then tell the two inputs apart.
-/
namespace Choiceless

variable {τ : Vocabulary} (𝔄 𝔄' : FinStructure τ) (D : Set (HF 𝔄.Elem)) (D' : Set (HF 𝔄'.Elem))

/-- The pairs in `h` form a partial isomorphism from `𝔄[D]` to `𝔄'[D']`. -/
structure IsPartialIso (h : Finset (HF 𝔄.Elem × HF 𝔄'.Elem)) : Prop where
  domain : ∀ {x x'}, (x, x') ∈ h → x ∈ D ∧ x' ∈ D'
  eq : ∀ {x x' y y'}, (x, x') ∈ h → (y, y') ∈ h → (x = y ↔ x' = y')
  mem : ∀ {x x' y y'}, (x, x') ∈ h → (y, y') ∈ h → (x ∈ y.elems ↔ x' ∈ y'.elems)
  atom : ∀ {x x'}, (x, x') ∈ h → (x.IsAtom ↔ x'.IsAtom)
  rel : ∀ {j} (R : τ.Relations j) {a a'}, (∀ i, (.atom (a i), .atom (a' i)) ∈ h) → (𝔄.rel R a ↔ 𝔄'.rel R a')

/-- **Definition 7.1.** A bijective `k`-back-and-forth system between `𝔄[D]` and `𝔄'[D']`, that is, a winning strategy
for the second player in the bijective `k`-pebble game. -/
structure BackAndForth (k : ℕ) where
  Position : Finset (HF 𝔄.Elem × HF 𝔄'.Elem) → Prop
  empty : Position ∅
  partialIso : ∀ {h}, Position h → IsPartialIso 𝔄 𝔄' D D' h
  restrict : ∀ {h h'}, Position h → h' ⊆ h → Position h'
  extend : ∀ {h}, Position h → h.card < k → ∃ β, Set.BijOn β D D' ∧ ∀ x ∈ D, Position (insert (x, β x) h)

end Choiceless
