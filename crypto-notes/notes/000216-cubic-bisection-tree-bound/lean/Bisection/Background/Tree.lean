import Bisection.Definitions
import Shared.Algebra.Graphs.Walks

/-! # The cubic tree: steps, automorphisms and distances

Each edge of the tree carries one of the three letters, and `v.step i` is the neighbor of `v` along the letter `i`. The
words matter only in this file, where they yield two facts:

* the steps obey no law except that each undoes itself (`exists_lift`), which gives the tree its automorphisms;
* exactly one step leads towards any other vertex (`Vertex.exists_step_towards`). -/

open Function

namespace Bisection

/-! ## Steps -/

namespace Vertex

variable {u v : Vertex} {i j : Fin 3}

@[ext] theorem ext {u v : Vertex} (h : u.word = v.word) : u = v := by
  cases u; cases v; simpa using h

instance : DecidableEq Vertex := fun _ _ => decidable_of_iff _ Vertex.ext_iff.symm

/-- The neighbor of `v` along the letter `i`. The letter is taken off if the word starts with it, and is put in front
otherwise. -/
def step : Vertex → Fin 3 → Vertex
  | ⟨[], _⟩, i => ⟨[i], .singleton i⟩
  | ⟨j :: w, h⟩, i => if same : i = j then ⟨w, h.tail⟩ else ⟨i :: j :: w, .cons_cons same h⟩

theorem step_eq_iff : u.step i = v ↔ v.word = i :: u.word ∨ u.word = i :: v.word := by
  obtain ⟨w', reduced⟩ := v
  obtain ⟨_ | ⟨j, w⟩, _⟩ := u <;> grind [step]

theorem word_step (v : Vertex) (i : Fin 3) : (v.step i).word = i :: v.word ∨ v.word = i :: (v.step i).word :=
  step_eq_iff.1 rfl

@[simp] theorem step_step (v : Vertex) (i : Fin 3) : (v.step i).step i = v := step_eq_iff.2 (v.word_step i).symm

@[simp] theorem step_ne (v : Vertex) (i : Fin 3) : v.step i ≠ v := by
  simp [step_eq_iff]

theorem step_injective (v : Vertex) : Injective v.step := fun i j h => by
  rcases step_eq_iff.1 h with hi | hi <;> rcases v.word_step j with hj | hj <;>
    have := congrArg List.length hi <;> have := congrArg List.length hj <;> grind

@[simp] theorem step_inj : v.step i = v.step j ↔ i = j := v.step_injective.eq_iff

theorem adj_step (v : Vertex) (i : Fin 3) : tree.Adj v (v.step i) :=
  ⟨(v.step_ne i).symm, (v.word_step i).imp (⟨i, ·⟩) (⟨i, ·⟩)⟩

/-- Every vertex is reached from the root by steps that make the word longer. -/
@[elab_as_elim] theorem induction_from_root {P : Vertex → Prop} (root : P root)
    (step : ∀ (v : Vertex) i, (v.step i).word = i :: v.word → P v → P (v.step i)) (v : Vertex) : P v := by
  obtain ⟨w, reduced⟩ := v
  induction w with
  | nil => exact root
  | cons i w ih =>
    have last : Vertex.step ⟨w, reduced.tail⟩ i = ⟨i :: w, reduced⟩ := step_eq_iff.2 (.inl rfl)
    rw [← last]
    exact step _ i (congrArg word last) (ih _)

end Vertex

/-- The neighbors of a vertex are its three steps. -/
theorem adj_iff_step {u v : Vertex} : tree.Adj u v ↔ ∃ i, v = u.step i := by
  constructor
  · rintro ⟨-, ⟨i, h⟩ | ⟨i, h⟩⟩
    · exact ⟨i, (Vertex.step_eq_iff.2 (.inl h)).symm⟩
    · exact ⟨i, (Vertex.step_eq_iff.2 (.inr h)).symm⟩
  · rintro ⟨i, rfl⟩
    exact u.adj_step i

theorem root'_eq : root' = root.step 0 := rfl

theorem tree_connected : tree.Connected := by
  refine tree.connected_iff_exists_forall_reachable.2 ⟨root, fun v => ?_⟩
  induction v using Vertex.induction_from_root with
  | root => exact .rfl
  | step v i _ ih => exact ih.trans (v.adj_step i).reachable

/-- What holds at one vertex and survives a step holds everywhere. -/
theorem Vertex.induction_from {P : Vertex → Prop} (u : Vertex) (base : P u)
    (step : ∀ (v : Vertex) i, P v → P (v.step i)) (v : Vertex) : P v := by
  refine (tree_connected.preconnected u v).imp (fun a b adj => ?_) base
  obtain ⟨i, rfl⟩ := adj_iff_step.1 adj
  exact step a i

instance : Countable Vertex := Injective.countable (f := Vertex.word) fun _ _ => Vertex.ext

/-! ## Automorphisms -/

/-- Any three involutions `f i` can be followed along the tree, starting with any value `x` at any vertex `u`. -/
theorem exists_lift {X : Type} (f : Fin 3 → X → X) (involutive : ∀ i x, f i (f i x) = x) (u : Vertex) (x : X) :
    ∃ g : Vertex → X, g u = x ∧ ∀ (v : Vertex) i, g (v.step i) = f i (g v) := by
  induction u using Vertex.induction_from_root generalizing x with
  | root =>
    refine ⟨fun v => v.word.foldr f x, rfl, fun v i => ?_⟩
    rcases v.word_step i with h | h <;> simp only [h, List.foldr_cons, involutive]
  | step u i _ ih =>
    obtain ⟨g, start, follows⟩ := ih (f i x)
    exact ⟨g, by rw [follows, start, involutive], follows⟩

/-- An automorphism takes any vertex to any other, and renames the letters in any given way. -/
theorem exists_automorphism (u v : Vertex) (p : Equiv.Perm (Fin 3)) :
    ∃ γ : tree ≃g tree, γ u = v ∧ ∀ (w : Vertex) i, γ (w.step i) = (γ w).step (p i) := by
  obtain ⟨g, start, follows⟩ := exists_lift (fun i (w : Vertex) => w.step (p i)) (by simp) u v
  obtain ⟨g', start', follows'⟩ := exists_lift (fun i (w : Vertex) => w.step (p.symm i)) (by simp) v u
  have left : ∀ w, g' (g w) = w :=
    u.induction_from (by rw [start, start']) fun w i ih => by simp [follows, follows', ih]
  have right : ∀ w, g (g' w) = w :=
    v.induction_from (by rw [start', start]) fun w i ih => by simp [follows, follows', ih]
  have adj (a b : Vertex) : tree.Adj (g a) (g b) ↔ tree.Adj a b := by
    rw [adj_iff_step, adj_iff_step]
    exact ⟨fun ⟨i, h⟩ => ⟨p.symm i, by simpa [follows', left] using congrArg g' h⟩,
      fun ⟨i, h⟩ => ⟨p i, by rw [h, follows]⟩⟩
  exact ⟨⟨⟨g, g', left, right⟩, adj _ _⟩, start, follows⟩

/-- An automorphism takes any arc to any other. -/
theorem exists_automorphism_of_adj {u v u' v' : Vertex} (adj : tree.Adj u v) (adj' : tree.Adj u' v') :
    ∃ γ : tree ≃g tree, γ u = u' ∧ γ v = v' := by
  obtain ⟨i, rfl⟩ := adj_iff_step.1 adj
  obtain ⟨j, rfl⟩ := adj_iff_step.1 adj'
  obtain ⟨γ, start, follows⟩ := exists_automorphism u u' (Equiv.swap i j)
  exact ⟨γ, start, by rw [follows, start, Equiv.swap_apply_left]⟩

theorem exists_turn (γ : tree ≃g tree) (v : Vertex) :
    ∃ p : Equiv.Perm (Fin 3), ∀ i, γ (v.step i) = (γ v).step (p i) := by
  choose p hp using fun i => adj_iff_step.1 (γ.map_rel_iff.2 (v.adj_step i))
  have injective : Injective p := fun i j h => v.step_injective (γ.injective (by rw [hp, hp, h]))
  exact ⟨.ofBijective p (Finite.injective_iff_bijective.1 injective), hp⟩

/-- How the automorphism `γ` renames the letters of the three edges at `v`. -/
noncomputable def turn (γ : tree ≃g tree) (v : Vertex) : Equiv.Perm (Fin 3) := (exists_turn γ v).choose

theorem map_step (γ : tree ≃g tree) (v : Vertex) (i : Fin 3) : γ (v.step i) = (γ v).step (turn γ v i) :=
  (exists_turn γ v).choose_spec i

/-- Both ends of an edge give it the same new letter. -/
@[simp] theorem turn_step (γ : tree ≃g tree) (v : Vertex) (i : Fin 3) : turn γ (v.step i) i = turn γ v i :=
  (γ (v.step i)).step_injective (by rw [← map_step, Vertex.step_step, map_step, Vertex.step_step])

/-! ## Sites -/

/-- The arc that leaves `v` along the letter `i`. -/
def Site.out (v : Vertex) (i : Fin 3) : Site := .arc ⟨(v, v.step i), v.adj_step i⟩

namespace Site

variable {u v : Vertex} {i j : Fin 3} (γ : tree ≃g tree)

@[simp] theorem owner_vertex : (vertex v).owner = v := rfl

@[simp] theorem owner_out : (out v i).owner = v := rfl

@[simp] theorem out_inj : out u i = out v j ↔ u = v ∧ i = j := by
  simp +contextual [out]

@[simp] theorem out_ne_vertex : out u i ≠ vertex v := Site.noConfusion

@[simp] theorem vertex_ne_out : vertex v ≠ out u i := Site.noConfusion

@[simp] theorem map_vertex : map γ (vertex v) = vertex (γ v) := rfl

@[simp] theorem map_out : map γ (out v i) = out (γ v) (turn γ v i) := by
  simp [out, map, map_step]

@[simp] theorem owner_map (s : Site) : (map γ s).owner = γ s.owner := by
  cases s <;> rfl

theorem map_symm_map (s : Site) : map γ.symm (map γ s) = s := by
  cases s <;> simp [map, Prod.map]

theorem map_injective : Injective (map γ) := LeftInverse.injective (map_symm_map γ)

end Site

/-! ## Distances -/

namespace Vertex

theorem dist_triangle (u v w : Vertex) : tree.dist u w ≤ tree.dist u v + tree.dist v w := tree_connected.dist_triangle

@[simp] theorem dist_eq_zero {u v : Vertex} : tree.dist u v = 0 ↔ u = v := tree_connected.dist_eq_zero_iff

@[simp] theorem dist_step (v : Vertex) (i : Fin 3) : tree.dist v (v.step i) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.2 (v.adj_step i)

@[simp] theorem step_dist (v : Vertex) (i : Fin 3) : tree.dist (v.step i) v = 1 := by
  rw [SimpleGraph.dist_comm, dist_step]

theorem dist_le_step_dist (u v : Vertex) (i : Fin 3) : tree.dist u v ≤ tree.dist (u.step i) v + 1 := by
  simpa [add_comm] using dist_triangle u (u.step i) v

/-- A function that drops by at most one in a step drops by at most the distance. -/
theorem le_add_dist (f : Vertex → ℕ) (slow : ∀ (v : Vertex) i, f v ≤ f (v.step i) + 1) (u v : Vertex) :
    f u ≤ f v + tree.dist u v := by
  obtain ⟨p, shortest⟩ := tree_connected.exists_walk_length_eq_dist u v
  rw [← shortest]
  clear shortest
  induction p with
  | nil => exact le_rfl
  | @cons u _ _ adj p ih =>
    obtain ⟨i, rfl⟩ := adj_iff_step.1 adj
    exact (slow u i).trans (Nat.succ_le_succ ih)

/-- Automorphisms preserve distances. -/
@[simp] theorem dist_map (γ : tree ≃g tree) (u v : Vertex) : tree.dist (γ u) (γ v) = tree.dist u v := by
  have le (γ : tree ≃g tree) (u v : Vertex) : tree.dist (γ u) (γ v) ≤ tree.dist u v := by
    simpa using le_add_dist (fun w => tree.dist (γ w) (γ v)) (fun w i => map_step γ w i ▸ dist_le_step_dist ..) u v
  exact le_antisymm (le γ u v) (by simpa using le γ.symm (γ u) (γ v))

/-- The distance to the root is the length of the word. -/
theorem dist_root (v : Vertex) : tree.dist v root = v.word.length := by
  refine le_antisymm ?_ ?_
  · induction v using induction_from_root with
    | root => simp
    | step v i longer ih =>
      have := dist_le_step_dist (v.step i) root i
      rw [step_step] at this
      rw [longer, List.length_cons]
      omega
  · refine (le_add_dist (·.word.length) (fun w i => ?_) v root).trans_eq (Nat.zero_add _)
    rcases w.word_step i with h | h <;> simp only [h, List.length_cons] <;> omega

/-- One neighbor of `v` is closer to another vertex `w`, and the other two are farther from it. -/
theorem exists_step_towards {v w : Vertex} (ne : v ≠ w) :
    ∃ i, tree.dist (v.step i) w + 1 = tree.dist v w ∧ ∀ j ≠ i, tree.dist (v.step j) w = tree.dist v w + 1 := by
  obtain ⟨γ, start, follows⟩ := exists_automorphism w root (.refl _)
  have length (u : Vertex) : tree.dist u w = (γ u).word.length := by rw [← dist_map γ, start, dist_root]
  obtain ⟨i, rest, word⟩ : ∃ i rest, (γ v).word = i :: rest :=
    List.exists_cons_of_length_pos (length v ▸ Nat.pos_of_ne_zero (mt dist_eq_zero.1 ne))
  simp only [length, follows, Equiv.refl_apply]
  refine ⟨i, ?_, fun j other => ?_⟩
  · have := ((γ v).step i).reduced
    rcases (γ v).word_step i with h | h <;> grind
  · rcases (γ v).word_step j with h | h <;> grind

end Vertex

end Bisection
