import ConcreteGap.Cut.Transfer.Covers

/-!
# Distances, balls and ancestors in the tree
-/

noncomputable section
namespace ConcreteGap
open Finset CubicGraph

/-- The distance between two vertices of the same branch. -/
def branchDist : List Bool → List Bool → ℕ
  | [], w => w.length
  | u, [] => u.length
  | a :: u, b :: w => if a = b then branchDist u w else u.length + w.length + 2

@[simp] theorem branchDist_nil_left (w : List Bool) : branchDist [] w = w.length := by simp [branchDist]

@[simp] theorem branchDist_nil_right (u : List Bool) : branchDist u [] = u.length := by cases u <;> simp [branchDist]

@[simp] theorem branchDist_cons (a b : Bool) (u w : List Bool) :
    branchDist (a :: u) (b :: w) = if a = b then branchDist u w else u.length + w.length + 2 := by simp [branchDist]

theorem branchDist_comm (u w : List Bool) : branchDist u w = branchDist w u := by
  induction u generalizing w with
  | nil => simp
  | cons a u ih => cases w <;> simp [ih, eq_comm (a := a), add_comm u.length]

theorem branchDist_eq_zero {u w : List Bool} : branchDist u w = 0 ↔ u = w := by
  induction u generalizing w with
  | nil => cases w <;> simp
  | cons a u ih =>
    cases w with
    | nil => simp
    | cons b w => by_cases e : a = b <;> simp [e, ih]

/-- The distance from the center. -/
def treeDepth : TreeVertex → ℕ
  | none => 0
  | some (_, w) => w.length + 1

/-- The distance between two vertices of the tree. -/
def treeDist : TreeVertex → TreeVertex → ℕ
  | none, w => treeDepth w
  | some (_, u), none => u.length + 1
  | some (i, u), some (j, w) => if i = j then branchDist u w else u.length + w.length + 2

theorem treeDist_comm (v w : TreeVertex) : treeDist v w = treeDist w v := by
  rcases v with _ | ⟨i, u⟩ <;> rcases w with _ | ⟨j, w⟩ <;> try rfl
  simp only [treeDist, eq_comm (a := i), branchDist_comm u, add_comm u.length]

theorem treeDist_eq_zero {v w : TreeVertex} : treeDist v w = 0 ↔ v = w := by
  rcases v with _ | ⟨i, u⟩ <;> rcases w with _ | ⟨j, w⟩
  case some.some => by_cases e : i = j <;> simp [treeDist, e, branchDist_eq_zero]
  all_goals simp [treeDist, treeDepth]

/-- The sum over the neighbors of a function of the distance. One neighbor is closer and two are farther. -/
def radialSum (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 3 * r 1
  | d + 1 => r d + 2 * r (d + 2)

theorem sum_branchDist (r : ℕ → ℝ) (u w : List Bool) (b : Bool) :
    r (branchDist u w) + r (branchDist (u ++ [b, false]) w) + r (branchDist (u ++ [b, true]) w) =
      radialSum r (branchDist (u ++ [b]) w) := by
  induction u generalizing w with
  | nil =>
    rcases w with _ | ⟨c, w⟩
    · simp [radialSum]; ring
    by_cases e : b = c
    · rcases w with _ | ⟨_ | _, w⟩ <;> simp [e, radialSum] <;> ring_nf
    · simp [e, radialSum]; ring_nf
  | cons a u ih =>
    rcases w with _ | ⟨c, w⟩
    · simp [radialSum]; ring_nf
    by_cases e : a = c
    · simpa [e] using ih w
    · simp [e, radialSum]; ring_nf

theorem sum_neighbors_treeDist (r : ℕ → ℝ) (v w : TreeVertex) :
    ∑ k, r (treeDist (tree.mate (v, k)).1 w) = radialSum r (treeDist v w) := by
  rw [Fin.sum_univ_three]
  rcases v with _ | ⟨i, u⟩
  · rcases w with _ | ⟨j, w⟩
    · simp [treeDist, treeDepth, radialSum]; ring
    · fin_cases j <;> simp [treeDist, treeDepth, radialSum] <;> ring
  rw [show tree.mate (some (i, u), 1) = _ from tree_mate_port i u false,
    show tree.mate (some (i, u), 2) = _ from tree_mate_port i u true]
  induction u using List.reverseRecOn with
  | nil =>
    rcases w with _ | ⟨j, w⟩
    · simp [treeDist, treeDepth, radialSum]; ring
    by_cases e : i = j
    · rcases w with _ | ⟨_ | _, w⟩ <;> simp [e, treeDist, treeDepth, radialSum] <;> ring_nf
    · simp [e, treeDist, treeDepth, radialSum]; ring_nf
  | append_singleton u b _ =>
    rcases w with _ | ⟨j, w⟩
    · simp [treeDist, radialSum]; ring_nf
    by_cases e : i = j
    · simpa [e, treeDist] using sum_branchDist r u w b
    · simp [e, treeDist, radialSum]; ring_nf

/-! ## Balls -/

/-- The words of length at most `n`. -/
def shortWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => insert [] ((univ ×ˢ shortWords n).image fun p => p.1 :: p.2)

@[simp] theorem mem_shortWords {n : ℕ} {w : List Bool} : w ∈ shortWords n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [shortWords]
  | succ n ih => rcases w with _ | ⟨_ | _, w⟩ <;> simp [shortWords, ih]

theorem sum_shortWords_length (n : ℕ) (f : ℕ → ℝ) : ∑ w ∈ shortWords n, f w.length = ∑ d ∈ range (n + 1), 2 ^ d * f d := by
  induction n generalizing f with
  | zero => simp [shortWords]
  | succ n ih =>
    rw [shortWords, sum_insert (by simp), sum_image fun p _ q _ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2,
      sum_product, Fintype.sum_bool, sum_range_succ' _ (n + 1), add_comm]
    simp only [List.length_cons, ih fun d => f (d + 1), ← sum_add_distrib]
    exact congrArg₂ _ (sum_congr rfl fun d _ => by ring) (by simp)

/-- The vertices within distance `R + 1` of the center. A rule of depth `R` reads no others to color the center's edges. -/
def treeBall (R : ℕ) : Finset TreeVertex := insert none ((univ ×ˢ shortWords R).image some)

theorem mem_treeBall {R : ℕ} {v : TreeVertex} : v ∈ treeBall R ↔ treeDepth v ≤ R + 1 := by
  rcases v with _ | ⟨i, w⟩ <;> simp [treeBall, treeDepth]

theorem sum_treeBall (R : ℕ) (f : TreeVertex → ℝ) :
    ∑ v ∈ treeBall R, f v = f none + ∑ i, ∑ w ∈ shortWords R, f (some (i, w)) := by
  rw [treeBall, sum_insert (by simp), sum_image fun _ _ _ _ e => Option.some.inj e, sum_product]

/-! ## Ancestors -/

/-- `a` lies on the path from the center to `v`, ends included. -/
def IsAncestor : TreeVertex → TreeVertex → Prop
  | none, _ => True
  | some _, none => False
  | some (i, u), some (j, w) => i = j ∧ u <+: w

/-- The value of `g` at a vertex, less its value at the parent if there is one. -/
def treeIncrement (g : TreeVertex → ℝ) : TreeVertex → ℝ
  | none => g none
  | some v => g (some v) - g (tree.mate (some v, 0)).1

open Classical in
theorem sum_treeIncrement (g : TreeVertex → ℝ) {R : ℕ} {v : TreeVertex} (mem : v ∈ treeBall R) :
    ∑ a ∈ treeBall R, (if IsAncestor a v then treeIncrement g a else 0) = g v := by
  have center : ∑ a ∈ treeBall R, (if IsAncestor a none then treeIncrement g a else 0) = g none := by
    simp [sum_treeBall, IsAncestor, treeIncrement]
  have step {v parent : TreeVertex} (mem : v ∈ treeBall R) (new : ¬IsAncestor v parent)
      (split : ∀ a, IsAncestor a v ↔ a = v ∨ IsAncestor a parent) :
      ∑ a ∈ treeBall R, (if IsAncestor a v then treeIncrement g a else 0) =
        treeIncrement g v + ∑ a ∈ treeBall R, (if IsAncestor a parent then treeIncrement g a else 0) := by
    rw [← add_sum_erase _ _ mem, ite_eq_left ((split v).2 (.inl rfl)), ← add_sum_erase _ _ mem, ite_eq_right new, zero_add]
    exact congrArg _ (sum_congr rfl fun a ha => by simp only [split, ne_of_mem_erase ha, false_or])
  rcases v with _ | ⟨i, w⟩
  · exact center
  induction w using List.reverseRecOn with
  | nil =>
    rw [step (parent := none) mem id (by rintro (_ | ⟨j, u⟩) <;> simp [IsAncestor]), center]
    simp [treeIncrement]
  | append_singleton w b ih =>
    rw [step (parent := some (i, w)) mem (fun h => by simpa using h.2.length_le)
      (by rintro (_ | ⟨j, u⟩) <;> simp [IsAncestor, List.prefix_concat_iff, and_or_left]),
      ih (mem_treeBall.2 (le_trans (by simp [treeDepth]) (mem_treeBall.1 mem)))]
    simp [treeIncrement]

theorem exists_common_prefix (u w : List Bool) :
    ∃ c, (∀ a, a <+: u ∧ a <+: w ↔ a <+: c) ∧ branchDist u w + 2 * c.length = u.length + w.length := by
  induction u generalizing w with
  | nil => exact ⟨[], by rintro (_ | _) <;> simp, by simp⟩
  | cons a u ih =>
    rcases w with _ | ⟨b, w⟩
    · exact ⟨[], by rintro (_ | _) <;> simp, by simp⟩
    by_cases e : a = b
    · obtain ⟨c, common, length⟩ := ih w
      exact ⟨b :: c, by rintro (_ | _) <;> simp [e, ← common]; tauto, by simp [e]; omega⟩
    · exact ⟨[], by rintro (_ | _) <;> simp; grind, by simp [e]; omega⟩

/-- The last common ancestor. -/
theorem exists_common_ancestor (v w : TreeVertex) :
    ∃ c, (∀ a, IsAncestor a v ∧ IsAncestor a w ↔ IsAncestor a c) ∧ treeDepth c ≤ treeDepth v ∧ treeDepth c ≤ treeDepth w ∧
      treeDist v w + 2 * treeDepth c = treeDepth v + treeDepth w := by
  rcases v with _ | ⟨i, u⟩
  · exact ⟨none, by rintro (_ | _) <;> simp [IsAncestor], by simp [treeDist, treeDepth]⟩
  rcases w with _ | ⟨j, w⟩
  · exact ⟨none, by rintro (_ | _) <;> simp [IsAncestor], by simp [treeDist, treeDepth]⟩
  by_cases e : i = j
  · obtain ⟨c, common, length⟩ := exists_common_prefix u w
    have both := (common c).2 List.prefix_rfl
    refine ⟨some (j, c), by rintro (_ | ⟨k, a⟩) <;> simp [IsAncestor, e, ← common]; tauto, ?_⟩
    simp only [treeDist, treeDepth, ite_eq_left e]
    exact ⟨Nat.succ_le_succ both.1.length_le, Nat.succ_le_succ both.2.length_le, by omega⟩
  · exact ⟨none, by rintro (_ | ⟨k, a⟩) <;> simp [IsAncestor]; grind, by simp only [treeDist, treeDepth, ite_eq_right e]; omega⟩

end ConcreteGap
