import AverageThreeSum.Definitions.Problems

/-!
# Cutting a graph into pieces, and its cliques into blocks (Section 3)

Each part of the graph is divided into groups of vertices, and a *piece* is made up of one group from each part. We
merge the `k` parts into three thirds, so that a piece is a triangle `(x, y, z)` whose vertices are choices of `k / 3`
groups. A *block* follows one clique through the pieces that have the same `x` and `y` and whose `z` lies in one
interval.
-/

namespace AverageThreeSum

variable {k h : ℕ} {A S T U V X : Type} [AddCommGroup V]

/-- Weights in `V` on the complete graph with `k` parts, where the vertices of each part are the elements of `X`. -/
abbrev Weighted (k : ℕ) (X V : Type) : Type := Pair k → X → X → V

/-- The weight of the clique `j`. -/
def weightOf (w : Weighted k X V) (j : Fin k → X) : V := ∑ t : Pair k, w t (j t.val.1) (j t.val.2)

variable [two : Fact (2 ≤ k)]

/-- The edge of the clique `j` between the first two parts. -/
def firstEdge (j : Fin k → X) : X × X := (j ⟨0, Nat.zero_lt_of_lt two.out⟩, j ⟨1, two.out⟩)

/-- The edge `e` between the first two parts lies in a clique of weight zero. -/
def InZeroClique (w : Weighted k X V) (e : X × X) : Prop := ∃ j, firstEdge j = e ∧ weightOf w j = 0

/-- Adding twins of vertices creates no new weights of cliques. -/
theorem inZeroClique_twins {X' : Type} (original : X' → X) (twin : X → X') (inverse : ∀ u, original (twin u) = u)
    (w : Weighted k X V) (e : X × X) :
    InZeroClique (fun t u v => w t (original u) (original v)) (twin e.1, twin e.2) ↔ InZeroClique w e := by
  constructor <;> rintro ⟨j, edge, zero⟩
  · refine ⟨fun p => original (j p), ?_, zero⟩
    exact (congrArg (Prod.map original original) edge).trans (Prod.ext (inverse _) (inverse _))
  · refine ⟨fun p => twin (j p), congrArg (Prod.map twin twin) edge, ?_⟩
    simpa only [weightOf, inverse] using zero

/-! ## Blocks -/

/-- The pieces are arranged in blocks. The piece on the edge `(x, y)` at the place `z` of the interval `I` takes the
group `groups (x, y, I) z p` from the part `p`. -/
structure IsBlocking (groups : T × T × S → U → Fin k → A) : Prop where
  /-- Every piece occurs. -/
  covers : ∀ g, ∃ b z, groups b z = g
  /-- The pieces of a block share their first two groups. -/
  shares : ∀ b z z', firstEdge (groups b z) = firstEdge (groups b z')
  /-- Each part belongs to one of the three thirds. -/
  thirds : ∀ I p,
    (∃ f : T → A, ∀ x y z, groups (x, y, I) z p = f x) ∨
    (∃ f : T → A, ∀ x y z, groups (x, y, I) z p = f y) ∨
    (∃ f : U → A, ∀ x y z, groups (x, y, I) z p = f z)

/-- Deal the parts out to the three thirds in turn. Here `pick I z` is the member `z` of the interval `I`. -/
def byThirds (parts : k = 3 * h) (pick : S → U → Fin h → A) (b : (Fin h → A) × (Fin h → A) × S) (z : U) (p : Fin k) :
    A :=
  (if p.val % 3 = 0 then b.1 else if p.val % 3 = 1 then b.2.1 else pick b.2.2 z) ⟨p.val / 3, by omega⟩

theorem isBlocking_byThirds (parts : k = 3 * h) {pick : S → U → Fin h → A} (onto : ∀ g, ∃ I z, pick I z = g) :
    IsBlocking (byThirds parts pick) where
  covers g := by
    obtain ⟨I, z, last⟩ := onto fun i => g ⟨3 * i + 2, by omega⟩
    refine ⟨(fun i => g ⟨3 * i, by omega⟩, fun i => g ⟨3 * i + 1, by omega⟩, I), z, funext fun p => ?_⟩
    simp only [byThirds, last]
    split_ifs <;> exact congrArg g (Fin.ext (by dsimp only; omega))
  shares _ _ _ := rfl
  thirds I p := by
    obtain turn | turn | turn : p.val % 3 = 0 ∨ p.val % 3 = 1 ∨ p.val % 3 = 2 := by omega
    · exact .inl ⟨(· ⟨p.val / 3, by omega⟩), by simp [byThirds, turn]⟩
    · exact .inr (.inl ⟨(· ⟨p.val / 3, by omega⟩), by simp [byThirds, turn]⟩)
    · exact .inr (.inr ⟨(pick I · ⟨p.val / 3, by omega⟩), by simp [byThirds, turn]⟩)

variable {groups : T × T × S → U → Fin k → A}

variable (groups) in
/-- The clique at the place `z` of a block. A vertex is a group in `A` together with a member `X` of that group. -/
def cliqueIn (block : (T × T × S) × (Fin k → X)) (z : U) (p : Fin k) : A × X := (groups block.1 z p, block.2 p)

/-- An edge lies in a clique of weight zero exactly if one of its blocks contains such a clique. -/
theorem IsBlocking.inZeroClique_iff (blocking : IsBlocking groups) (z₀ : U) (w : Weighted k (A × X) V)
    (e : (A × X) × A × X) :
    InZeroClique w e ↔
      ∃ block, firstEdge (cliqueIn groups block z₀) = e ∧ ∃ z, weightOf w (cliqueIn groups block z) = 0 := by
  have same (block : (T × T × S) × (Fin k → X)) (z : U) :
      firstEdge (cliqueIn groups block z₀) = firstEdge (cliqueIn groups block z) := by
    simpa [firstEdge, cliqueIn] using blocking.shares block.1 z₀ z
  refine ⟨fun ⟨j, edge, zero⟩ => ?_, fun ⟨block, edge, z, zero⟩ => ⟨_, (same block z).symm.trans edge, zero⟩⟩
  obtain ⟨b, z, piece⟩ := blocking.covers fun p => (j p).1
  have occurs : cliqueIn groups (b, fun p => (j p).2) z = j := funext fun p => by simp [cliqueIn, piece]
  exact ⟨(b, fun p => (j p).2), (same _ z).trans (by rwa [occurs]), z, by rwa [occurs]⟩

/-! ## In a block, the weight of a clique is the weight of a triangle -/

/-- Weights on the sides `x z`, `z y` and `x y` of the triangles `(x, y, z)`. -/
abbrev Sides (T U V : Type) : Type := (T → U → V) × (U → T → V) × (T → T → V)

def triangleWeight (Y : Sides T U V) (x y : T) (z : U) : V := Y.1 x z + Y.2.1 z y + Y.2.2 x y

/-- If `f` is the weight of a triangle, then these sides will do. They use `f` only where a vertex is `x₀` or `z₀`. -/
def sidesOf (x₀ : T) (z₀ : U) (f : T → T → U → V) : Sides T U V :=
  (fun x z => f x x₀ z, fun z y => f x₀ y z - f x₀ x₀ z, fun x y => f x y z₀ - f x x₀ z₀ - f x₀ y z₀ + f x₀ x₀ z₀)

/-- The weight of a clique has this form, since no edge meets all three thirds. -/
theorem IsBlocking.triangleWeight_eq (blocking : IsBlocking groups) (w : Weighted k A V) (I : S) (x₀ x y : T)
    (z₀ z : U) :
    triangleWeight (sidesOf x₀ z₀ fun x y z => weightOf w (groups (x, y, I) z)) x y z =
      weightOf w (groups (x, y, I) z) := by
  simp only [triangleWeight, sidesOf, weightOf, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨_, one⟩ | ⟨_, one⟩ | ⟨_, one⟩ := blocking.thirds I t.val.1 <;>
    obtain ⟨_, other⟩ | ⟨_, other⟩ | ⟨_, other⟩ := blocking.thirds I t.val.2 <;> simp only [one, other] <;> abel

end AverageThreeSum
