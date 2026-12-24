import OneKey.OnePermutation.Heights
import OneKey.OnePermutation.Routes

/-!
# The forest of a transcript

An entry of `P` can be used in any round, so we identify an output with all the inputs that can follow it, and call the
classes vertices. An entry of `P` is then an edge from its input to its output. A cipher query is an edge between the
input of its first round and the output of its last. These are finished one at a time, each by a computation path of `r`
entries of `P`.

The paper follows this process by cutting the paths of the graph into aligned segments. We use the dual notion, that of
integer heights on the vertices, which makes the bookkeeping shorter.

* The graph is a *forest* if every labelling of its edges is the rise of some height function.
* A height function is *tame* if it rises by 0 or 1 along every entry of `P`, and changes by at most 1 along every cipher
  query, finished or not. It therefore rises at most once along a whole computation path.
* The weights of the trees are *balanced* if no tame height function varies on a tree by more than its weight.
-/

namespace OneKey.OnePermutation
open Equiv Finset

/-- The links of `r` rounds, and the vertices `V`. The first and last round keys are counted as part of the cipher
queries. -/
structure Rounds (r : ℕ) (X V : Type) where
  /-- What follows `P` in round `t`, for `t = 0, …, r - 1`. -/
  link : ℕ → Perm X
  /-- The vertex of an input of `P`. -/
  inp : X → V
  /-- The vertex of an output of `P`. -/
  out : X → V
  pos : 0 < r
  link_last : link (r - 1) = 1
  inp_link : ∀ t v, t + 1 < r → inp (link t v) = out v
  /-- The inner round keys are distinct. -/
  distinct : ∀ s t v, s + 1 < r → t + 1 < r → link s v = link t v → s = t

namespace Rounds

variable {r : ℕ} {X V : Type} (c : Rounds r X V)

/-- How much the height function `φ` rises along an edge. -/
def rise (φ : V → ℤ) (e : X × X) : ℤ := φ (c.out e.2) - φ (c.inp e.1)

/-- The edges `G` and `E` together form a forest. -/
def IsForest (G E : Finset (X × X)) : Prop :=
  ∀ a b : X × X → ℤ, ∃ φ, (∀ e ∈ G, c.rise φ e = a e) ∧ ∀ e ∈ E, c.rise φ e = b e

/-- `φ` rises by 0 or 1 along the entries `G`, and changes by at most 1 along the cipher queries `E`. -/
structure Tame (G E : Finset (X × X)) (φ : V → ℤ) : Prop where
  entry : ∀ e ∈ G, 0 ≤ c.rise φ e ∧ c.rise φ e ≤ 1
  query : ∀ e ∈ E, -1 ≤ c.rise φ e ∧ c.rise φ e ≤ 1

/-- The graph in which we walk forward through `P` and backward through the cipher, as a chain does. -/
def graph (G E : Finset (X × X)) : Multigraph (X × X ⊕ X × X) V where
  Has := Sum.elim (· ∈ G) (· ∈ E)
  tail := Sum.elim (c.inp ·.1) (c.out ·.2)
  head := Sum.elim (c.out ·.2) (c.inp ·.1)

/-- The entry of `P` that a path through the rounds uses in round `t`, as an edge of the graph. -/
def edge (p : ℕ → X) (t : ℕ) : X × X ⊕ X × X := .inl (p t, (c.link t).symm (p (t + 1)))

variable {c} {G E : Finset (X × X)} {i j t : ℕ}

theorem IsForest.graph (forest : c.IsForest G E) : (c.graph G E).IsForest := fun a => by
  obtain ⟨φ, hG, hE⟩ := forest (fun e => a (.inl e)) fun e => -a (.inr e)
  refine ⟨φ, ?_⟩
  rintro (e | e) he
  exacts [hG e he, (neg_sub _ _).symm.trans (neg_eq_iff_eq_neg.2 (hE e he))]

theorem tail_edge_succ (p : ℕ → X) (lt : t + 1 < r) :
    (c.graph G E).tail (c.edge p (t + 1)) = (c.graph G E).head (c.edge p t) :=
  (congrArg c.inp ((c.link t).apply_symm_apply _).symm).trans (c.inp_link t _ lt)

end Rounds

/-- A stage of the process that finishes the cipher queries `E`. The trees have names in `L`, and `A` bounds their sizes
at the start. -/
structure State {r : ℕ} {X V : Type} [Fintype X] [DecidableEq X] (c : Rounds r X V) (E : Finset (X × X)) (L : Type)
    [DecidableEq L] (A : ℕ) where
  /-- The entries of `P` that are fixed so far. -/
  known : Finset (X × X)
  /-- The cipher queries that remain. -/
  todo : Finset (X × X)
  tree : V → L
  weight : L → ℕ
  queries : IsPartialPerm E
  partialPerm : IsPartialPerm known
  todo_subset : todo ⊆ E
  room : 2 * (#known + r * #todo) ≤ Fintype.card X
  computed : ∀ e ∈ E \ todo, ∃ p, IsPath (layers c.link known) 0 r p ∧ (p 0, p r) = e
  forest : c.IsForest known todo
  inside : ∀ e ∈ known ∪ E, tree (c.out e.2) = tree (c.inp e.1)
  balanced : ∀ φ, c.Tame known E φ → ∀ z z', tree z = tree z' → φ z' - φ z ≤ weight (tree z)
  /-- Light trees are small. A tree can grow without gaining weight only by finishing one of its cipher queries. -/
  small : ∀ T, #{u | tree (c.inp u) = T} + A * r * #{e ∈ todo | tree (c.inp e.1) = T} ≤ A + A * r * A * weight T

/-- The tree of an input of `P`. -/
abbrev State.treeOf {r A : ℕ} {X V L : Type} [Fintype X] [DecidableEq X] [DecidableEq L] {c : Rounds r X V}
    {E : Finset (X × X)} (S : State c E L A) (u : X) : L := S.tree (c.inp u)

end OneKey.OnePermutation
