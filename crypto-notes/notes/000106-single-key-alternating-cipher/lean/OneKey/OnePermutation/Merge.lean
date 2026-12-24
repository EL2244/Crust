import OneKey.OnePermutation.Completion
import OneKey.OnePermutation.Cost

/-!
# One step

An admissible completion merges the trees that it visits, and we add their weights. The weights stay balanced. The loads
grow only if some tree other than that of the query had a positive weight.
-/

noncomputable section
namespace OneKey.OnePermutation
open Equiv Finset Rounds

variable {r A : ℕ} {X V L : Type} [DecidableEq L]

/-- The new name of the tree `T`, when the trees `J` merge under the name `T₀`. -/
def merge (J : Finset L) (T₀ T : L) : L := if T ∈ J then T₀ else T

/-- What becomes of an additive quantity `w` when the trees `J` merge under the name `T₀`. -/
def gather (J : Finset L) (T₀ : L) (w : L → ℕ) (T : L) : ℕ := if T = T₀ then ∑ T' ∈ J, w T' else if T ∈ J then 0 else w T

section
variable {J : Finset L} {T₀ : L}

theorem gather_merge (mem : T₀ ∈ J) (w : L → ℕ) (T : L) :
    gather J T₀ w (merge J T₀ T) = if T ∈ J then ∑ T' ∈ J, w T' else w T := by
  unfold gather merge
  grind

theorem card_merge (mem : T₀ ∈ J) {α : Type} (s : Finset α) (f : α → L) (T : L) :
    #{a ∈ s | merge J T₀ (f a) = T} = gather J T₀ (fun T => #{a ∈ s | f a = T}) T := by
  unfold gather
  split_ifs with first other
  · simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_ite_eq]
    grind [merge]
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ => by grind [merge])
  · exact congrArg card (filter_congr fun a _ => by grind [merge])

end

variable [Fintype X] [DecidableEq X] {c : Rounds r X V} {E : Finset (X × X)}

/-- By what fraction the load of a tree grows when the trees of the given inputs join it. -/
def State.growth (S : State c E L A) (base : ℝ) (us : List X) : ℝ := base ^ (us.map fun u => S.weight (S.treeOf u)).sum - 1

theorem State.growth_nonneg (S : State c E L A) {base : ℝ} (one : 1 ≤ base) (us : List X) : 0 ≤ S.growth base us :=
  sub_nonneg.2 (one_le_pow₀ one)

theorem State.treeOf_mem_visited (S : State c E L A) (e : X × X) (l : List (X × X)) :
    S.treeOf e.1 ∈ (S.visited e l).toFinset := by simp [State.visited]

namespace State.Completion

variable {S : State c E L A} {e : X × X} {l : List (X × X)} {base : ℝ}

/-- From any visited tree we pass to that of the query at no change of height, and from there to any other. -/
theorem balanced (h : S.Completion e l) {φ : V → ℤ} (tame : c.Tame (S.known ∪ l.toFinset) E φ) {z z' : V}
    (hz : S.tree z ∈ (S.visited e l).toFinset) (hz' : S.tree z' ∈ (S.visited e l).toFinset) :
    φ z' - φ z ≤ (∑ T ∈ (S.visited e l).toFinset, S.weight T : ℕ) := by
  have old := S.balanced φ ⟨fun f hf => tame.entry f (mem_union_left _ hf), tame.query⟩
  obtain ⟨a, a₀, ha, ha₀, level⟩ := h.exists_level tame (List.mem_toFinset.1 hz)
  obtain ⟨b, b₀, hb, hb₀, level'⟩ := h.exists_level tame (List.mem_toFinset.1 hz')
  have three : {S.tree z, S.tree z', S.treeOf e.1} ⊆ (S.visited e l).toFinset :=
    insert_subset hz (insert_subset hz' (singleton_subset_iff.2 (S.treeOf_mem_visited e l)))
  refine le_trans ?_ (Nat.cast_le.2 (sum_le_sum_of_subset three))
  have leave := old z a ha.symm
  have arrive := hb ▸ old b z' hb
  by_cases same : S.tree z = S.tree z'
  · exact (old z z' same).trans (Nat.cast_le.2 (single_le_sum (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)))
  by_cases first : S.tree z = S.treeOf e.1
  · have := old z b₀ (first.trans hb₀.symm)
    rw [← first, insert_eq_of_mem (by simp), sum_pair (Ne.symm same)]
    omega
  rw [sum_insert (by simp [same, first])]
  by_cases last : S.tree z' = S.treeOf e.1
  · have := old a₀ z' (ha₀.trans last.symm)
    rw [ha₀] at this
    rw [last, insert_eq_of_mem (mem_singleton_self _), sum_singleton]
    omega
  · have := old a₀ b₀ (ha₀.trans hb₀.symm)
    rw [ha₀] at this
    rw [sum_pair last]
    omega

theorem small (h : S.Completion e l) (T : L) :
    #{u | merge (S.visited e l).toFinset (S.treeOf e.1) (S.treeOf u) = T} +
        A * r * #{f ∈ S.todo.erase e | merge (S.visited e l).toFinset (S.treeOf e.1) (S.treeOf f.1) = T} ≤
      A + A * r * A * gather (S.visited e l).toFinset (S.treeOf e.1) S.weight T := by
  have mem := S.treeOf_mem_visited e l
  have each (T : L) : #{u | S.treeOf u = T} + A * r * #{f ∈ S.todo.erase e | S.treeOf f.1 = T} +
      (if S.treeOf e.1 = T then A * r else 0) ≤ A + A * r * A * S.weight T := by
    refine le_of_eq_of_le ?_ (S.small T)
    rw [card_filter _ S.todo, ← sum_erase_add _ _ h.mem, ← card_filter, mul_add, mul_ite, mul_one, mul_zero, add_assoc]
  rw [card_merge mem, card_merge mem]
  unfold gather
  split_ifs
  · have total := sum_le_sum fun T (_ : T ∈ (S.visited e l).toFinset) => each T
    simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left mem, sum_const, smul_eq_mul] at total
    have few := Nat.mul_le_mul_right A ((List.toFinset_card_le _).trans h.length_visited_le)
    linarith
  · simp
  · exact (Nat.le_add_right _ _).trans (each T)

/-- The state after an admissible completion. -/
def next (h : S.Completion e l) (apart : (S.visited e l).Nodup) : State c E L A where
  known := S.known ∪ l.toFinset
  todo := S.todo.erase e
  tree z := merge (S.visited e l).toFinset (S.treeOf e.1) (S.tree z)
  weight := gather (S.visited e l).toFinset (S.treeOf e.1) S.weight
  queries := S.queries
  partialPerm := h.isPartialPerm apart
  todo_subset := (erase_subset _ _).trans S.todo_subset
  room := by
    have room := S.room
    rw [← card_erase_add_one h.mem, Nat.mul_succ] at room
    have := card_union_le S.known l.toFinset
    have := (List.toFinset_card_le l).trans h.route.length_le
    omega
  computed f hf := by
    by_cases eq : f = e
    · obtain ⟨p, path, first, last⟩ := h.route.exists_path subset_union_left
        fun f hf => mem_union_right S.known (List.mem_toFinset.2 hf)
      exact ⟨p, path, by rw [first, last, eq]⟩
    · obtain ⟨p, path, joins⟩ := S.computed f (by simpa [eq] using hf)
      exact ⟨p, isPath_layers_mono path subset_union_left, joins⟩
  forest := h.isForest apart
  inside f hf := by
    by_cases new : f ∈ l
    · rw [merge, merge, ite_eq_left (List.mem_toFinset.2 (h.heads ▸ List.mem_map.2 ⟨f, new, rfl⟩)),
        ite_eq_left (List.mem_toFinset.2 (h.tails.mem_iff.1 (List.mem_map.2 ⟨f, new, rfl⟩)))]
    · rw [S.inside f (by simpa [new] using hf)]
  balanced φ tame z z' same := by
    have mem := S.treeOf_mem_visited e l
    rw [gather_merge mem]
    unfold merge at same
    split_ifs at same ⊢ with hz hz' hz'
    · exact h.balanced tame hz hz'
    · exact (hz' (same ▸ mem)).elim
    · exact (hz (same ▸ mem)).elim
    · exact S.balanced φ ⟨fun f hf => tame.entry f (mem_union_left _ hf), tame.query⟩ z z' same
  small := h.small

theorem pow_sum_weight (apart : (S.visited e l).Nodup) :
    base ^ ∑ T ∈ (S.visited e l).toFinset, S.weight T = S.load base e.1 * (1 + S.growth base (choices l)) := by
  rw [List.sum_toFinset _ apart, visited, List.map_map, List.map_cons, List.sum_cons, pow_add, growth, add_sub_cancel]
  rfl

theorem totalLoad_next [Fintype L] (h : S.Completion e l) (apart : (S.visited e l).Nodup) (one : 1 ≤ base) :
    (h.next apart).totalLoad base ≤ S.totalLoad base + S.load base e.1 * S.growth base (choices l) := by
  have each (T : L) : base ^ (h.next apart).weight T - 1 ≤
      base ^ S.weight T - 1 + if T = S.treeOf e.1 then S.load base e.1 * S.growth base (choices l) else 0 := by
    simp only [next, gather]
    split_ifs with first
    · rw [pow_sum_weight apart, first, load]
      linarith
    · linarith [one_le_pow₀ one (n := S.weight T)]
    · linarith
  simpa only [totalLoad, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] using sum_le_sum fun T (_ : T ∈ univ) => each T

theorem remainingLoad_next (h : S.Completion e l) (apart : (S.visited e l).Nodup) (light : S.Light) (two : 2 ≤ base) :
    (h.next apart).remainingLoad base ≤
      S.remainingLoad base - S.load base e.1 + r * sizeBound r A * (2 * (S.load base e.1 * S.growth base (choices l))) := by
  have one : 1 ≤ base := by linarith
  have load_nonneg (u : X) : 0 ≤ S.load base u := zero_le_one.trans (one_le_pow₀ one)
  have nonneg := mul_nonneg (load_nonneg e.1) (S.growth_nonneg one (choices l))
  have each (f : X × X) (hf : f ∈ S.todo.erase e) : (h.next apart).load base f.1 ≤ S.load base f.1 +
      if S.treeOf f.1 ∈ (S.visited e l).toFinset then 2 * (S.load base e.1 * S.growth base (choices l)) else 0 := by
    rw [show (h.next apart).load base f.1 = _ from
      congrArg (base ^ ·) (gather_merge (S.treeOf_mem_visited e l) _ (S.treeOf f.1))]
    split_ifs with joins
    · rw [pow_sum_weight apart]
      obtain same | other := List.mem_cons.1 (List.mem_toFinset.1 joins)
      · rw [show S.load base f.1 = S.load base e.1 from congrArg (base ^ S.weight ·) same]
        linarith
      · -- Another tree with a cipher query has a positive weight, so the load at least doubles.
        obtain ⟨u, hu, same⟩ := List.mem_map.1 other
        have heavy : 1 ≤ ((choices l).map fun u => S.weight (S.treeOf u)).sum :=
          (weight_pos (mem_of_mem_erase hf)).trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map.2 ⟨u, hu, congrArg S.weight same⟩))
        have doubles : 1 ≤ S.growth base (choices l) := by
          rw [growth]
          linarith [pow_le_pow_right₀ one heavy]
        linarith [le_mul_of_one_le_right (load_nonneg e.1) doubles, load_nonneg f.1]
    · exact (add_zero _).ge
  have few : #{f ∈ S.todo.erase e | S.treeOf f.1 ∈ (S.visited e l).toFinset} ≤ r * sizeBound r A := by
    rw [← (S.queries.mono ((filter_subset _ _).trans (h.next apart).todo_subset) :
      IsPartialPerm {f ∈ S.todo.erase e | S.treeOf f.1 ∈ (S.visited e l).toFinset}).card_inputs]
    calc _ ≤ #((S.visited e l).toFinset.biUnion fun T => {u | S.treeOf u = T}) := card_le_card fun u hu => by
          obtain ⟨v, hv⟩ := mem_inputs.1 hu
          exact mem_biUnion.2 ⟨_, (mem_filter.1 hv).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      _ ≤ _ := (card_biUnion_le_card_mul _ _ _ fun T _ => light.card_le T).trans
          (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans h.length_visited_le))
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, remainingLoad, ← sum_erase_add _ _ h.mem, add_sub_cancel_right]
  gcongr
  exact_mod_cast few

end State.Completion
end OneKey.OnePermutation
