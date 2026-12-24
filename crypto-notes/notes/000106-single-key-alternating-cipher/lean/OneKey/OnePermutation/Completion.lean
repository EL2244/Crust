import OneKey.OnePermutation.Forest

/-!
# Admissible completions

A route that completes a cipher query leaves the tree of the query, passes through one tree for each of its choices, and
returns. It is admissible if these trees are all different. Its new entries then fit together, and when they replace the
edge of the query the graph is still a forest: the heights on each tree can be shifted to give all new edges but one any
rise, and the old edge supplies the last degree of freedom.
-/

namespace OneKey.OnePermutation
open Equiv Finset Rounds

variable {r A : ℕ} {X V L : Type}

/-- A route as the graph sees it: a directed walk from `z₀`, along edges of `G` and the listed new edges. -/
inductive Rounds.Trail (c : Rounds r X V) (G : Finset (X × X)) (z₀ : V) : V → List (X × X) → Prop
  | start : c.Trail G z₀ z₀ []
  | known {e : X × X} {l} : c.Trail G z₀ (c.inp e.1) l → e ∈ G → c.Trail G z₀ (c.out e.2) l
  | new {e : X × X} {l} : c.Trail G z₀ (c.inp e.1) l → c.Trail G z₀ (c.out e.2) (e :: l)

variable {c : Rounds r X V} {G E : Finset (X × X)} {z₀ z : V} {l : List (X × X)}

theorem Rounds.Trail.exists_offset (trail : c.Trail G z₀ z l) (a : X × X → ℤ) :
    ∃ κ, ∀ φ, (∀ e ∈ G, c.rise φ e = a e) → φ z - φ z₀ = κ + (l.map (c.rise φ)).sum := by
  induction trail with
  | start => exact ⟨0, by simp⟩
  | @known e l _ mem ih =>
    obtain ⟨κ, ih⟩ := ih
    refine ⟨κ + a e, fun φ hφ => ?_⟩
    have := ih φ hφ
    rw [← hφ e mem, rise]
    omega
  | new _ ih =>
    refine ih.imp fun κ ih φ hφ => ?_
    have := ih φ hφ
    rw [List.map_cons, List.sum_cons, rise]
    omega

theorem Rounds.Trail.between (trail : c.Trail G z₀ z l) {φ : V → ℤ} (old : ∀ e ∈ G, 0 ≤ c.rise φ e)
    (new : ∀ f ∈ l, 0 ≤ c.rise φ f) : φ z₀ ≤ φ z ∧ ∀ f ∈ l, φ z₀ ≤ φ (c.inp f.1) ∧ φ (c.inp f.1) ≤ φ z := by
  induction trail with
  | start => simp
  | known _ mem ih =>
    have up := sub_nonneg.1 (old _ mem)
    exact ⟨(ih new).1.trans up, fun f hf => ((ih new).2 f hf).imp_right (·.trans up)⟩
  | new _ ih =>
    rw [List.forall_mem_cons] at new ⊢
    have up := sub_nonneg.1 new.1
    exact ⟨(ih new.2).1.trans up, ⟨(ih new.2).1, up⟩, fun f hf => ((ih new.2).2 f hf).imp_right (·.trans up)⟩

/-- Along a path of distinct trees, the differences between the shifts of neighbours can be chosen freely. -/
theorem exists_shifts {α : Type} {tail head : α → L} {T₀ T : L} {l : List α} (path : l.map head ++ [T₀] = T :: l.map tail)
    (apart : (T :: l.map tail).Nodup) (d : α → ℤ) : ∃ s : L → ℤ, ∀ f ∈ l, s (head f) - s (tail f) = d f := by
  classical
  induction l generalizing T with
  | nil => simp
  | cons f l ih =>
    obtain ⟨rfl, rest⟩ : head f = T ∧ l.map head ++ [T₀] = (f :: l).map tail := List.cons.inj path
    obtain ⟨fresh, apart⟩ := List.nodup_cons.1 apart
    obtain ⟨s, hs⟩ := ih rest apart
    have tails (g : α) (hg : g ∈ f :: l) : tail g ≠ head f := fun eq => fresh (eq ▸ List.mem_map_of_mem hg)
    have heads (g : α) (hg : g ∈ l) : head g ≠ head f := fun eq =>
      fresh (by rw [← eq, ← rest]; exact List.mem_append_left _ (List.mem_map_of_mem hg))
    refine ⟨fun T => if T = head f then s (tail f) + d f else s T, List.forall_mem_cons.2 ⟨?_, fun g hg => ?_⟩⟩
    · simp [tails f]
    · simpa [tails g, heads g, hg] using hs g hg

variable [DecidableEq X]

theorem Route.length_le {link : ℕ → Perm X} {x y : X} {t : ℕ} (route : Route link G x t y l) : l.length ≤ t := by
  induction route with
  | start => exact le_rfl
  | known _ _ ih => exact Nat.le_succ_of_le ih
  | new _ _ _ ih => exact Nat.succ_le_succ ih

theorem Route.trail {x y : X} (route : Route c.link G x r y l) : c.Trail G (c.inp x) (c.out y) l := by
  have next (t : ℕ) (v : X) (le : t + 1 ≤ r) : (if t + 1 < r then c.inp (c.link t v) else c.out (c.link t v)) = c.out v := by
    split_ifs with lt
    · exact c.inp_link t v lt
    · rw [show t = r - 1 by omega, c.link_last, Perm.one_apply]
  suffices ∀ t y l, Route c.link G x t y l → t ≤ r → c.Trail G (c.inp x) (if t < r then c.inp y else c.out y) l by
    simpa using this r y l route le_rfl
  intro t y l route le
  induction route with
  | start => exact (ite_eq_left c.pos (t := c.inp x)).symm ▸ .start
  | @known t u v l _ mem ih =>
    rw [next t v le]
    exact .known (e := (u, v)) (by simpa only [ite_eq_left (show t < r from le)] using ih (by omega)) mem
  | @new t u v l _ _ _ ih =>
    rw [next t v le]
    exact .new (e := (u, v)) (by simpa only [ite_eq_left (show t < r from le)] using ih (by omega))

variable [Fintype X] [DecidableEq L]

/-- The new entries `l` complete the cipher query `e`. -/
structure State.Completion (S : State c E L A) (e : X × X) (l : List (X × X)) : Prop where
  mem : e ∈ S.todo
  route : Route c.link S.known e.1 r e.2 l

/-- The trees that a completion passes through, beginning with that of the query. -/
def State.visited (S : State c E L A) (e : X × X) (l : List (X × X)) : List L := (e.1 :: choices l).map S.treeOf

namespace State.Completion

variable {S : State c E L A} {e : X × X} (h : S.Completion e l)
include h

theorem ne_nil : l ≠ [] := by
  rintro rfl
  obtain ⟨φ, flat, down⟩ := S.forest (fun _ => 0) fun _ => -1
  have up := (h.route.trail.between (φ := φ) (fun e he => (flat e he).ge) (by simp)).1
  have down : φ (c.out e.2) - φ (c.inp e.1) = -1 := down e h.mem
  omega

/-- Each new edge starts in the tree where the one before it ends. -/
theorem heads_tails :
    l.map (fun f => S.tree (c.out f.2)) ++ [S.treeOf e.1] = S.treeOf e.1 :: l.map fun f => S.treeOf f.1 := by
  suffices ∀ z l, c.Trail S.known (c.inp e.1) z l →
      l.map (fun f => S.tree (c.out f.2)) ++ [S.treeOf e.1] = S.tree z :: l.map fun f => S.treeOf f.1 by
    rw [this _ _ h.route.trail, S.inside e (mem_union_right _ (S.todo_subset h.mem))]
  intro z l trail
  induction trail with
  | start => rfl
  | known _ mem ih => rw [ih, S.inside _ (mem_union_left _ mem)]
  | new _ ih => rw [List.map_cons, List.cons_append, ih, List.map_cons]

theorem heads : l.map (fun f => S.tree (c.out f.2)) = S.visited e l := by
  have := congrArg List.dropLast h.heads_tails
  rw [List.dropLast_concat, List.dropLast_cons_of_ne_nil (by simpa using h.ne_nil), ← List.map_dropLast] at this
  rw [this, visited, List.map_cons, choices, List.map_map]
  rfl

theorem tails : (l.map fun f => S.treeOf f.1).Perm (S.visited e l) :=
  List.Perm.cons_inv (a := S.treeOf e.1) (by rw [← h.heads_tails, h.heads]; exact List.perm_append_singleton _ _)

theorem length_visited_le : (S.visited e l).length ≤ r := by
  rw [← h.heads, List.length_map]
  exact h.route.length_le

theorem isPartialPerm (apart : (S.visited e l).Nodup) : IsPartialPerm (S.known ∪ l.toFinset) := by
  have mixed (f : X × X) (hf : f ∈ l) (g : X × X) (hg : g ∈ S.known) : g.1 = f.1 ↔ g.2 = f.2 :=
    iff_of_false (fun eq => (h.route.isNew f hf).1 (mem_image.2 ⟨g, hg, eq⟩))
      fun eq => (h.route.isNew f hf).2 (mem_image.2 ⟨g, hg, eq⟩)
  simp only [IsPartialPerm, mem_union, List.mem_toFinset]
  rintro f (hf | hf) g (hg | hg)
  · exact S.partialPerm f hf g hg
  · exact mixed g hg f hf
  · exact eq_comm.trans ((mixed f hf g hg).trans eq_comm)
  · exact ⟨fun eq => congrArg _ (List.inj_on_of_nodup_map (h.tails.nodup_iff.2 apart) hf hg (congrArg S.treeOf eq)),
      fun eq => congrArg _ (List.inj_on_of_nodup_map (h.heads ▸ apart) hf hg (congrArg (S.tree <| c.out ·) eq))⟩

theorem isForest (apart : (S.visited e l).Nodup) : c.IsForest (S.known ∪ l.toFinset) (S.todo.erase e) := by
  intro a b
  obtain ⟨κ, around⟩ := h.route.trail.exists_offset a
  obtain ⟨φ₀, onKnown, onTodo⟩ := S.forest a fun e' => if e' = e then κ + (l.map a).sum else b e'
  obtain ⟨last, l, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
  obtain ⟨s, hs⟩ := exists_shifts (List.cons.inj h.heads_tails).2 (h.tails.nodup_iff.2 apart) fun f => a f - c.rise φ₀ f
  obtain ⟨φ, hφ⟩ : ∃ φ, ∀ f, c.rise φ f = c.rise φ₀ f + (s (S.tree (c.out f.2)) - s (S.treeOf f.1)) :=
    ⟨fun z => φ₀ z + s (S.tree z), fun f => add_sub_add_comm _ _ _ _⟩
  have old (f : X × X) (hf : f ∈ S.known ∪ E) : c.rise φ f = c.rise φ₀ f := by rw [hφ, S.inside f hf, sub_self, add_zero]
  have known (f : X × X) (hf : f ∈ S.known) : c.rise φ f = a f := (old f (mem_union_left _ hf)).trans (onKnown f hf)
  have todo (f : X × X) (hf : f ∈ S.todo) := (old f (mem_union_right _ (S.todo_subset hf))).trans (onTodo f hf)
  have new (f : X × X) (hf : f ∈ l) : c.rise φ f = a f := by rw [hφ, hs f hf, add_sub_cancel]
  have closing : c.rise φ last = a last := by
    have total := (around φ known).symm.trans ((todo e h.mem).trans (ite_eq_left rfl))
    simpa [List.map_congr_left new] using total
  refine ⟨φ, forall_mem_union.2 ⟨known, fun f hf => ?_⟩, fun f hf =>
    (todo f (mem_of_mem_erase hf)).trans (ite_eq_right (ne_of_mem_erase hf))⟩
  exact (List.mem_cons.1 (List.mem_toFinset.1 hf)).elim (· ▸ closing) (new f)

/-- A tame height function rises at most once along the new computation path. So each tree on that path has a vertex at
the height of one end of the query. -/
theorem exists_level {φ : V → ℤ} (tame : c.Tame (S.known ∪ l.toFinset) E φ) {T : L} (hT : T ∈ S.visited e l) :
    ∃ z z₀, S.tree z = T ∧ S.tree z₀ = S.treeOf e.1 ∧ φ z = φ z₀ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (h.tails.mem_iff.2 hT)
  have between := (h.route.trail.between (fun g hg => (tame.entry g (mem_union_left _ hg)).1)
    fun g hg => (tame.entry g (mem_union_right _ (List.mem_toFinset.2 hg))).1).2 f hf
  have short : φ (c.out e.2) - φ (c.inp e.1) ≤ 1 := (tame.query e (S.todo_subset h.mem)).2
  obtain eq | eq : φ (c.inp f.1) = φ (c.inp e.1) ∨ φ (c.inp f.1) = φ (c.out e.2) := by omega
  exacts [⟨_, _, rfl, rfl, eq⟩, ⟨_, _, rfl, S.inside e (mem_union_right _ (S.todo_subset h.mem)), eq⟩]

end State.Completion
end OneKey.OnePermutation
