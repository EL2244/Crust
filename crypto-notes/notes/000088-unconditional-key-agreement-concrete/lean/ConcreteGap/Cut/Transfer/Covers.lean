import ConcreteGap.Cut.Defs
import ConcreteGap.Cut.Rule.Defs

/-!
# Unrolling a cubic graph into the tree

Starting from any half-edge of a cubic graph and following all walks that never turn back, one maps the cubic tree to the
graph. This is a covering map, and the only one that starts at that half-edge. If the graph is the tree itself, the map is an
automorphism.
-/

namespace ConcreteGap

variable {U V W : Type}

/-- The half-edge that lies `k` places further round the same vertex. -/
def turn (h : V × Fin 3) (k : Fin 3) : V × Fin 3 := (h.1, h.2 + k)

@[simp] theorem turn_zero (h : V × Fin 3) : turn h 0 = h := by simp [turn]

@[simp] theorem turn_fst (h : V × Fin 3) (k : Fin 3) : (turn h k).1 = h.1 := rfl

@[simp] theorem turn_mk_zero (v : V) (k : Fin 3) : turn (v, 0) k = (v, k) := by simp [turn]

theorem turn_turn (h : V × Fin 3) (k l : Fin 3) : turn (turn h k) l = turn h (k + l) :=
  congrArg (Prod.mk h.1) (add_assoc h.2 k l)

/-- The two turns that a walk can take. -/
def port (b : Bool) : Fin 3 := if b then 2 else 1

/-- The map of vertices that underlies a covering map. -/
def onVertices (φ : V × Fin 3 → W × Fin 3) (v : V) : W := (φ (v, 0)).1

namespace CubicGraph
variable (G : CubicGraph V)

/-- A walk that has entered a vertex through `h` takes the turn `b`, and enters the next vertex through this half-edge. -/
def step (h : V × Fin 3) (b : Bool) : V × Fin 3 := G.mate (turn h (port b))

/-- The same for a list of turns. -/
def walk (h : V × Fin 3) (w : List Bool) : V × Fin 3 := w.foldl G.step h

@[simp] theorem walk_nil (h : V × Fin 3) : G.walk h [] = h := rfl

theorem walk_cons (h : V × Fin 3) (b : Bool) (w : List Bool) : G.walk h (b :: w) = G.walk (G.step h b) w := rfl

theorem walk_concat (h : V × Fin 3) (w : List Bool) (b : Bool) : G.walk h (w ++ [b]) = G.step (G.walk h w) b := by
  simp [walk]

theorem mate_injective : Function.Injective G.mate := Function.Involutive.injective G.mate_mate

theorem walk_injective (w : List Bool) : Function.Injective fun h => G.walk h w := by
  induction w with
  | nil => exact fun _ _ e => e
  | cons b w ih =>
    intro h h' e
    have same : turn h (port b) = turn h' (port b) := G.mate_injective (ih e)
    have back : port b + port (!b) = 0 := by cases b <;> rfl
    simpa only [turn_turn, back, turn_zero] using congrArg (turn · (port !b)) same

theorem sum_mate [Fintype V] (f : V × Fin 3 → ℝ) : ∑ h, f (G.mate h) = ∑ h, f h :=
  (Function.Involutive.bijective G.mate_mate).sum_comp f

theorem sum_walk [Fintype V] (w : List Bool) (f : V × Fin 3 → ℝ) : ∑ h, f (G.walk h w) = ∑ h, f h :=
  (Finite.injective_iff_bijective.1 (G.walk_injective w)).sum_comp f

/-- A covering map respects edges and the cyclic order at each vertex. -/
structure IsCover (H : CubicGraph W) (φ : V × Fin 3 → W × Fin 3) : Prop where
  map_turn : ∀ h k, φ (turn h k) = turn (φ h) k
  map_mate : ∀ h, φ (G.mate h) = H.mate (φ h)

/-- In the tree, the half-edge `0` of a vertex other than the center leads towards the center. -/
def treeMate : TreeVertex × Fin 3 → TreeVertex × Fin 3
  | (none, i) => (some (i, []), 0)
  | (some (i, w), k) =>
    if k = 0 then w.getLast?.elim (none, i) fun b => (some (i, w.dropLast), port b) else (some (i, w ++ [decide (k = 2)]), 0)

theorem treeMate_concat (i : Fin 3) (w : List Bool) (b : Bool) : treeMate (some (i, w ++ [b]), 0) = (some (i, w), port b) := by
  simp [treeMate]

theorem treeMate_port (i : Fin 3) (w : List Bool) (b : Bool) : treeMate (some (i, w), port b) = (some (i, w ++ [b]), 0) := by
  cases b <;> rfl

/-- The four kinds of half-edges in the tree. -/
theorem tree_cases {P : TreeVertex × Fin 3 → Prop} (center : ∀ i, P (none, i)) (toCenter : ∀ i, P (some (i, []), 0))
    (outwards : ∀ i w b, P (some (i, w), port b)) (inwards : ∀ i w b, P (some (i, w ++ [b]), 0)) : ∀ h, P h
  | (none, i) => center i
  | (some (i, w), 1) => outwards i w false
  | (some (i, w), 2) => outwards i w true
  | (some (i, w), 0) => by
    induction w using List.reverseRecOn with
    | nil => exact toCenter i
    | append_singleton w b _ => exact inwards i w b

/-- The infinite cubic tree. -/
def tree : CubicGraph TreeVertex where
  mate := treeMate
  mate_mate := tree_cases (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => by rw [treeMate_port, treeMate_concat])
    fun _ _ _ => by rw [treeMate_concat, treeMate_port]

@[simp] theorem tree_mate_center (i : Fin 3) : tree.mate (none, i) = (some (i, []), 0) := rfl

@[simp] theorem tree_mate_nil (i : Fin 3) : tree.mate (some (i, []), 0) = (none, i) := rfl

@[simp] theorem tree_mate_port (i : Fin 3) (w : List Bool) (b : Bool) :
    tree.mate (some (i, w), port b) = (some (i, w ++ [b]), 0) := treeMate_port i w b

@[simp] theorem tree_mate_concat (i : Fin 3) (w : List Bool) (b : Bool) :
    tree.mate (some (i, w ++ [b]), 0) = (some (i, w), port b) := treeMate_concat i w b

@[simp] theorem tree_walk (i : Fin 3) (u w : List Bool) : tree.walk (some (i, u), 0) w = (some (i, u ++ w), 0) := by
  induction w generalizing u with
  | nil => simp
  | cons b w ih => rw [walk_cons, step, turn_mk_zero, tree_mate_port, ih]; simp

/-- The covering map from the tree that takes the half-edge `0` at the center to `h`. -/
def unroll (h : V × Fin 3) : TreeVertex × Fin 3 → V × Fin 3
  | (none, k) => turn h k
  | (some (i, w), k) => turn (G.walk (G.mate (turn h i)) w) k

@[simp] theorem unroll_center (h : V × Fin 3) (k : Fin 3) : G.unroll h (none, k) = turn h k := rfl

theorem unroll_some (h : V × Fin 3) (i k : Fin 3) (w : List Bool) :
    G.unroll h (some (i, w), k) = turn (G.walk (G.mate (turn h i)) w) k := rfl

theorem isCover_unroll (h : V × Fin 3) : tree.IsCover G (G.unroll h) where
  map_turn := by rintro ⟨_ | ⟨i, w⟩, l⟩ k <;> exact (turn_turn _ l k).symm
  map_mate := by
    refine tree_cases (fun i => ?_) (fun i => ?_) (fun i w b => ?_) fun i w b => ?_ <;>
      simp [unroll_some, walk_concat, step, G.mate_mate]

theorem tree_unroll_center (t : TreeVertex × Fin 3) : tree.unroll (none, 0) t = t := by
  obtain ⟨_ | ⟨i, w⟩, k⟩ := t <;> simp [unroll_some]

namespace IsCover
variable {G} {H : CubicGraph W} {φ : V × Fin 3 → W × Fin 3} (cover : G.IsCover H φ)
include cover

theorem onVertices_fst (h : V × Fin 3) : onVertices φ h.1 = (φ h).1 := by
  have := cover.map_turn (h.1, 0) h.2
  rw [turn_mk_zero] at this
  exact (congrArg Prod.fst this).symm

theorem map_walk (h : V × Fin 3) (w : List Bool) : φ (G.walk h w) = H.walk (φ h) w := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih => simp only [walk_cons, ih, step, cover.map_mate, cover.map_turn]

theorem map_unroll (h : V × Fin 3) (t : TreeVertex × Fin 3) : φ (G.unroll h t) = H.unroll (φ h) t := by
  obtain ⟨_ | ⟨i, w⟩, k⟩ := t <;> simp only [unroll_center, unroll_some, cover.map_turn, cover.map_walk, cover.map_mate]

end IsCover

/-- Walking inwards from any half-edge leads to the center. -/
theorem exists_unroll_eq_center (t : TreeVertex × Fin 3) : ∃ s, tree.unroll t s = (none, 0) := by
  have cover := tree.isCover_unroll t
  have around {s : TreeVertex × Fin 3} {v : TreeVertex} {k : Fin 3} (e : tree.unroll t s = (v, k)) :
      tree.unroll t (turn s (k + k)) = (v, 0) := by
    rw [cover.map_turn, e]
    exact congrArg (Prod.mk v) ((by decide : ∀ k : Fin 3, k + (k + k) = 0) k)
  suffices ∀ v k s, tree.unroll t s = (v, k) → ∃ s, tree.unroll t s = (none, 0) from this t.1 t.2 (none, 0) (by simp)
  rintro (_ | ⟨i, w⟩)
  · exact fun k s e => ⟨_, around e⟩
  induction w using List.reverseRecOn with
  | nil => exact fun k s e => ⟨_, around ((cover.map_mate _).trans ((congrArg _ (around e)).trans (tree_mate_nil i)))⟩
  | append_singleton w b ih =>
    exact fun k s e => ih _ _ ((cover.map_mate _).trans ((congrArg _ (around e)).trans (tree_mate_concat i w b)))

theorem tree_unroll_injective (t : TreeVertex × Fin 3) : Function.Injective (tree.unroll t) := by
  have inverse (t : TreeVertex × Fin 3) : ∃ s, ∀ x, tree.unroll t (tree.unroll s x) = x :=
    (exists_unroll_eq_center t).imp fun s e x => by rw [(tree.isCover_unroll t).map_unroll, e, tree_unroll_center]
  obtain ⟨s, hs⟩ := inverse t
  obtain ⟨r, hr⟩ := inverse s
  intro x y e
  rw [← hr x, ← hr y] at e ⊢
  rw [hs, hs] at e
  rw [e]

theorem onVertices_tree_unroll_injective (t : TreeVertex × Fin 3) : Function.Injective (onVertices (tree.unroll t)) := by
  intro v w e
  obtain ⟨k, hk⟩ := add_left_surjective (tree.unroll t (v, 0)).2 (tree.unroll t (w, 0)).2
  have : tree.unroll t (turn (v, 0) k) = tree.unroll t (w, 0) := ((tree.isCover_unroll t).map_turn _ k).trans (Prod.ext e hk)
  exact congrArg Prod.fst (tree_unroll_injective t this)

end CubicGraph
end ConcreteGap
