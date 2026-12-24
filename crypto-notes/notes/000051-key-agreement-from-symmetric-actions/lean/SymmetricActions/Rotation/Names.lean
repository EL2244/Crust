import SymmetricActions.Rotation.Link

/-! # Statements about names, and what they mean

An atom is a statement `Arrow σ π` of `Model`, with `σ` written as a product of transpositions. A condition asserts some atoms
and denies others. It is *refutable* if, whichever clusters and points the names stand for, the asserted atoms derive the
disjunction of the denied ones. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Formula Filter

abbrev Atom : Type := List (ℕ × ℕ) × Finset (ℕ × ℕ)

def permOfWord (word : List (ℕ × ℕ)) : Perm ℕ := (word.map fun t => swap t.1 t.2).prod

theorem permOfWord_finitary (word : List (ℕ × ℕ)) : ∀ᶠ β in atTop, permOfWord word β = β := by
  induction word with
  | nil => exact .of_forall fun _ => rfl
  | cons t word ih =>
    filter_upwards [ih, eventually_gt_atTop t.1, eventually_gt_atTop t.2] with β fixed h h'
    exact (congrArg (swap t.1 t.2) fixed).trans (swap_apply_of_ne_of_ne h.ne' h'.ne')

theorem permOfWord_quotient (word word' : List (ℕ × ℕ)) :
    permOfWord (word' ++ word.reverse) = permOfWord word' * (permOfWord word)⁻¹ := by
  simp [permOfWord, List.prod_inv_reverse, Function.comp_def]

/-- The clusters `a`, `b` and `c` can be rotated while the points `S` are held still. -/
def rotates (a b c : ℕ) (S : Finset ℕ) : Atom := ([(a, b), (b, c)], still S)

/-- So many clusters and points have names. -/
structure Condition where
  (clusters points : ℕ)
  (asserted denied : Set Atom)

namespace Condition
variable (c : Condition)

/-- All the names in the atom are in use. -/
def Knows (A : Atom) : Prop := (∀ t ∈ A.1, t.1 < c.clusters ∧ t.2 < c.clusters) ∧ ∀ t ∈ A.2, t.1 < c.points ∧ t.2 < c.points

/-- The clusters 0 and 1 are anchors. Every other cluster survives the point 0, and survives the point 1. -/
structure Valid : Prop where
  two : 2 ≤ c.clusters ∧ 2 ≤ c.points
  asserted : ∀ A ∈ c.asserted, c.Knows A
  denied : ∀ A ∈ c.denied, c.Knows A
  survives : ∀ β, 2 ≤ β → β < c.clusters → rotates 0 1 β {0} ∈ c.asserted ∧ rotates 0 1 β {1} ∈ c.asserted

def assert (A : Atom) : Condition := { c with asserted := insert A c.asserted }
def deny (A : Atom) : Condition := { c with denied := insert A c.denied }
def newPoint : Condition := { c with points := c.points + 1 }
def newCluster : Condition :=
  { c with clusters := c.clusters + 1
           asserted := insert (rotates 0 1 c.clusters {0}) (insert (rotates 0 1 c.clusters {1}) c.asserted) }

end Condition

/-! ## Words act on disjoint clusters as they act on names -/

section Words
variable {n ζ m : ℕ} {cluster : ℕ → Cluster n ζ} {word word' : List (ℕ × ℕ)}

def moveOfWord (cluster : ℕ → Cluster n ζ) (word : List (ℕ × ℕ)) : Perm (Fin n) :=
  (word.map fun t => exchange (cluster t.1) (cluster t.2)).prod

theorem moveOfWord_fixes (known : ∀ t ∈ word, t.1 < m ∧ t.2 < m) {x : Fin n} (h : ∀ i < m, ∀ k, cluster i k ≠ x) :
    moveOfWord cluster word x = x := by
  induction word with
  | nil => rfl
  | cons t word ih =>
    rw [List.forall_mem_cons] at known
    exact (congrArg (exchange _ _) (ih known.2)).trans (exchange_apply_of_ne (h _ known.1.1) (h _ known.1.2))

variable (apart : ∀ i < m, ∀ j < m, i ≠ j → Apart (cluster i) (cluster j))
include apart

theorem moveOfWord_apply (known : ∀ t ∈ word, t.1 < m ∧ t.2 < m) {i : ℕ} (hi : i < m) (k : Fin ζ) :
    permOfWord word i < m ∧ moveOfWord cluster word (cluster i k) = cluster (permOfWord word i) k := by
  induction word with
  | nil => exact ⟨hi, rfl⟩
  | cons t word ih =>
    obtain ⟨a, b⟩ := t
    obtain ⟨⟨ha, hb⟩, known⟩ := List.forall_mem_cons.1 known
    obtain ⟨lt, eq⟩ := ih known
    show swap a b (permOfWord word i) < m ∧
      exchange _ _ (moveOfWord cluster word _) = cluster (swap a b (permOfWord word i)) k
    rw [eq]
    generalize permOfWord word i = j at lt
    obtain rfl | ne := eq_or_ne a b
    · simp [exchange_self, lt]
    rw [swap_apply_def]
    split_ifs with ja jb
    · exact ⟨hb, ja ▸ exchange_apply_left (apart a ha b hb ne) k⟩
    · exact ⟨ha, jb ▸ exchange_apply_right (apart a ha b hb ne) k⟩
    · exact ⟨lt, exchange_apply_apart (apart j lt a ha ja).symm (apart j lt b hb jb).symm k⟩

theorem moveOfWord_congr (known : ∀ t ∈ word, t.1 < m ∧ t.2 < m) (known' : ∀ t ∈ word', t.1 < m ∧ t.2 < m)
    (eq : permOfWord word = permOfWord word') : moveOfWord cluster word = moveOfWord cluster word' := Equiv.ext fun x => by
  by_cases h : ∃ i < m, ∃ k, cluster i k = x
  · obtain ⟨i, hi, k, rfl⟩ := h
    rw [(moveOfWord_apply apart known hi k).2, (moveOfWord_apply apart known' hi k).2, eq]
  · rw [moveOfWord_fixes known (by simpa using h), moveOfWord_fixes known' (by simpa using h)]

end Words

/-! ## Scenes -/

/-- What the names stand for, together with `y` cells and a set `base` on which all the claims prescribe every value. All this
depends on parameters, from which it is computed in polynomial time. -/
structure Scene {α : Type} (e : α → Tree) (n ζ y : α → ℕ) where
  base : ∀ a, Finset (Fin (n a))
  cell : ∀ a, Fin (y a) → Finset (Fin (n a))
  cluster : ℕ → ∀ a, Cluster (n a) (ζ a)
  point : ℕ → ∀ a, Fin (n a)
  ptime_n : PTime e n
  listed : Listed e fun a => Cluster (n a) (ζ a)
  ptime_base : PTime e base
  ptime_cell : PTime e cell
  ptime_cluster : ∀ i, PTime e (cluster i)
  ptime_point : ∀ i, PTime e (point i)

attribute [ptime] Scene.ptime_base Scene.ptime_cell Scene.ptime_cluster Scene.ptime_point

variable {α : Type} {e : α → Tree} {n ζ y : α → ℕ}

namespace Scene
variable (s : Scene e n ζ y)

def means (A : Atom) (a : α) : Formula (n a) :=
  arrow (s.base a) (moveOfWord (s.cluster · a) A.1) (A.2.image fun t => (s.point t.1 a, s.point t.2 a))

/-- The cluster `β` survives the point 0, and survives the point 1. -/
def survives (a : α) (β : Cluster (n a) (ζ a)) : Formula (n a) :=
  arrow (s.base a) (rotation (s.cluster 0 a) (s.cluster 1 a) β) (still {s.point 0 a}) ⋏
    arrow (s.base a) (rotation (s.cluster 0 a) (s.cluster 1 a) β) (still {s.point 1 a})

theorem means_rotates (i j k : ℕ) (S : Finset ℕ) : s.means (rotates i j k S) = fun a =>
    arrow (s.base a) (rotation (s.cluster i a) (s.cluster j a) (s.cluster k a)) (still (S.image (s.point · a))) :=
  funext fun a => by simp [means, rotates, moveOfWord, rotation, still_eq_agrees, agrees, Finset.image_image, Function.comp_def]

@[ptime] theorem ptime_means (A : Atom) : PTime e (s.means A) := by
  refine ptime_arrow s.ptime_base ?_ ?_
  · induction A.1 with
    | nil => exact .permOne (.fin s.ptime_n)
    | cons t word ih => exact (ptime_exchange s.ptime_n (s.ptime_cluster _) (s.ptime_cluster _)).permMul ih
  · induction A.2 using Finset.induction_on with
    | empty => simpa only [Finset.image_empty] using PTime.empty
    | insert t _ _ ih => simpa only [Finset.image_insert] using ((s.ptime_point _).pair (s.ptime_point _)).insert ih

@[ptime] theorem ptime_survives : PTime e s.survives := by
  have := s.ptime_n
  refine .lam s.listed ?_
  unfold survives
  ptime

theorem ptime_supply : PTime e fun a => ⋀ i, ⋁ β : {β // Fits β (s.cell a i)}, s.survives a β.1 := by
  have := s.listed
  have := s.ptime_cell.listed
  have := s.ptime_survives
  ptime

/-- The same scene, with one more parameter. -/
def extend (ι : α → Type) [∀ a, Coded (ι a)] : Scene (ext e ι) (fun p => n p.1) (fun p => ζ p.1) fun p => y p.1 :=
  ⟨fun p => s.base p.1, fun p => s.cell p.1, fun i p => s.cluster i p.1, fun i p => s.point i p.1, s.ptime_n.weaken,
    s.listed.pull _ ptree_ext, s.ptime_base.weaken, s.ptime_cell.weaken, fun i => (s.ptime_cluster i).weaken,
    fun i => (s.ptime_point i).weaken⟩

def withCluster (m : ℕ) {β : ∀ a, Cluster (n a) (ζ a)} (hβ : PTime e β) : Scene e n ζ y :=
  { s with cluster := fun i a => if i = m then β a else s.cluster i a
           ptime_cluster := fun i => .ite (.const _) hβ (s.ptime_cluster i) }

def withPoint (m : ℕ) {p : ∀ a, Fin (n a)} (hp : PTime e p) : Scene e n ζ y :=
  { s with point := fun i a => if i = m then p a else s.point i a
           ptime_point := fun i => .ite (.const _) hp (s.ptime_point i) }

theorem means_congr {s' : Scene e n ζ y} {c : Condition} {A : Atom} (known : c.Knows A) (base : s'.base = s.base)
    (cluster : ∀ i < c.clusters, s'.cluster i = s.cluster i) (point : ∀ i < c.points, s'.point i = s.point i) :
    s'.means A = s.means A := funext fun a => by
  rw [means, base, moveOfWord, List.map_congr_left (g := fun t => exchange (s.cluster t.1 a) (s.cluster t.2 a))
    fun t ht => by simp only [cluster _ (known.1 t ht).1, cluster _ (known.1 t ht).2]]
  exact congrArg _ (Finset.image_congr fun t ht => by simp only [point _ (known.2 t ht).1, point _ (known.2 t ht).2])

end Scene

/-- In the scene `s`, the formula `X` gives all that `c` asserts, and all that `c` denies gives `Y`. Moreover, `X` supplies a cluster
in each cell, and there are enough cells to leave a square free after `room` clusters have been named. -/
structure Situation (r room : ℕ) (c : Condition) (s : Scene e n ζ y) (X Y : ∀ a, Formula (n a)) : Prop where
  apart : ∀ a, ∀ i < c.clusters, ∀ j < c.clusters, i ≠ j → Apart (s.cluster i a) (s.cluster j a)
  cluster_mem : ∀ a, ∀ i < c.clusters, ∀ k, s.cluster i a k ∈ s.base a
  cells : ∀ a i j p, p ∈ s.cell a i → p ∈ s.cell a j → i = j
  cell_subset : ∀ a i, s.cell a i ⊆ s.base a
  enough : ∀ a, (r * (r.nthRoot (n a) + 1)) ^ 2 + room * ζ a < y a
  supply : Derives e X fun a => ⋀ i, ⋁ β : {β // Fits β (s.cell a i)}, s.survives a β.1
  asserted : ∀ A ∈ c.asserted, Derives e X (s.means A)
  denied : ∀ A ∈ c.denied, Derives e (s.means A) Y
  explicit : PTime e Y

/-- There is a refutation that names at most `room` clusters. -/
def Condition.RefutedWith (r room : ℕ) (c : Condition) : Prop :=
  ∀ ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃n ζ y : α → ℕ⦄ ⦃s : Scene e n ζ y⦄ ⦃X Y⦄, Situation r room c s X Y → Derives e X Y

def Condition.Refutable (r : ℕ) (c : Condition) : Prop := ∀ᶠ room in atTop, c.RefutedWith r room

end SymmetricActions
