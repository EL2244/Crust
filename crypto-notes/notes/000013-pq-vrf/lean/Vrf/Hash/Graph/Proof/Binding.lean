import Vrf.Hash.Graph.Proof.Trees
import Vrf.Hash.Graph.Statement.Binding
/-! # Two outputs give a collision -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset HashGraph
variable {V Val Q ι : Type} {R : Q → Type} {G : HashGraph V Val ι R} {g : (x : Q) → R x}

theorem filterMap_length {w : View V Val} {l : List V} (h : ∀ u ∈ l, w u ≠ none) : (l.filterMap w).length = l.length := by
  simpa [List.filterMap_length_eq_length, Option.isSome_iff_ne_none] using h
theorem filterMap_pointwise {w w' : View V Val} {l : List V} (h : ∀ u ∈ l, w u ≠ none) (h' : ∀ u ∈ l, w' u ≠ none)
    (e : l.filterMap w = l.filterMap w') : ∀ u ∈ l, w u = w' u := by
  induction l with
  | nil => nofun
  | cons a l ih =>
    rw [List.forall_mem_cons] at h h' ⊢
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h.1
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 h'.1
    rw [List.filterMap_cons_some hy, List.filterMap_cons_some hy', List.cons.injEq] at e
    exact ⟨by rw [hy, hy', e.1], ih h.2 h'.2 e.2⟩
/-- What the verifier holds after its hashes. -/
def held (G : HashGraph V Val ι R) (g : (x : Q) → R x) (i : ι) (pk π : View V Val) : View V Val :=
  G.fill g (G.sorted (G.redo i)) (pk.merge (π.only (G.proof i)))
theorem held_pub {i pk π v} (n : v ∉ G.redo i) (k : pk v ≠ none) : held G g i pk π v = pk v := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 k
  rw [held, Dag.filled_out _ _ _ _ n]; simp [View.merge, hy]
theorem held_some (h : G.Valid) {i pk π} (k : ∀ v ∈ G.pub, pk v ≠ none) (p : ∀ v ∈ G.proof i, π v ≠ none) {v}
    (m : v ∈ G.redo i) : ∀ u ∈ G.inputs v, held G g i pk π u ≠ none := fun u hu => by
  by_cases r : u ∈ G.redo i; · rw [held, Dag.filled_in _ _ _ _ r]; nofun
  rcases mem_union.1 ((mem_union.1 (((h i).1 v m).2 u hu)).resolve_right r) with a | a
  · rw [held_pub r (k u a)]; exact k u a
  · rw [held, Dag.filled_out _ _ _ _ r]; simp [View.merge, View.only, a, p u a]
theorem pure_inj {α} {a b : α} (e : PMF.pure a = .pure b) : a = b := by simpa using congrArg PMF.support e
theorem accepted {In Out} {slot : In → ι} {out : In → View V Val → Prog Q R Out} {pk x π y}
    (e : fixed g (G.verify slot out pk x π) = .pure (some y)) :
    ((∀ v ∈ G.proof (slot x), π v ≠ none) ∧ ∀ r ∈ G.pub ∩ G.redo (slot x), held G g (slot x) pk π r = pk r) ∧
    fixed g (some <$> out x ((held G g (slot x) pk π).only (G.pub ∪ G.reads (slot x)))) = .pure (some y) := by
  rw [HashGraph.verify, fixed_seq (Dag.fixed_compute ..)] at e
  split_ifs at e with c
  · exact ⟨c, e⟩
  · exact nomatch pure_inj e
theorem unique : Unique := fun _ _ _ _ _ _ _ G slot out pk x π π' h k => by
  refine ⟨.bind_le (G.compute_calls ..) (fun _ => .bind (G.compute_calls ..) fun _ => .pure _ 0) (by omega),
    fun g ⟨y, y', ne, e, e'⟩ => ?_⟩
  obtain ⟨⟨p, r⟩, o⟩ := accepted e
  obtain ⟨⟨p', r'⟩, o'⟩ := accepted e'
  set i := slot x
  set w := held G g i pk π
  set w' := held G g i pk π'
  have run : fixed g (G.finder i pk π π') = .pure ((((G.redo i).toList.filter (fun v => w v = w' v)).map fun v =>
      (v, (G.inputs v).filterMap w, (G.inputs v).filterMap w')).find? fun c => c.2.1 ≠ c.2.2) :=
    (fixed_seq (Dag.fixed_compute ..) _).trans (fixed_seq (Dag.fixed_compute ..) _)
  rw [run]
  cases f : List.find? (fun c : _ × List _ × List _ => c.2.1 ≠ c.2.2) (((G.redo i).toList.filter (fun v => w v = w' v)).map
      fun v => (v, (G.inputs v).filterMap w, (G.inputs v).filterMap w')) with
  | some c =>
    obtain ⟨v, m, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some f)
    have d : (G.inputs v).filterMap w ≠ (G.inputs v).filterMap w' := by simpa using List.find?_some f
    simp only [List.mem_filter, mem_toList, decide_eq_true_eq] at m
    refine ⟨v, m.1, _, _, rfl, d, Option.some.inj ((G.filled_in g _ _ m.1).symm.trans (m.2.trans (G.filled_in g _ _ m.1))),
      fun b q => d (b v _ _ (filterMap_length (held_some h k p m.1)) (filterMap_length (held_some h k p' m.1)) q)⟩
  | none =>
    have down v (m : v ∈ G.redo i) (q : w v = w' v) : ∀ u ∈ G.inputs v, w u = w' u :=
      filterMap_pointwise (held_some h k p m) (held_some h k p' m) (by
        simpa using List.find?_eq_none.1 f _ (List.mem_map.2 ⟨v, by simp [m, q], rfl⟩))
    refine absurd (Option.some.inj (pure_inj (o.symm.trans (Eq.trans (congrArg (fun w => fixed g (some <$> out x w)) ?_) o')))) ne
    funext v; unfold View.only; split_ifs with c; swap; · rfl
    rcases mem_union.1 c with a | a
    · by_cases m : v ∈ G.redo i
      · exact (r v (mem_inter.2 ⟨a, m⟩)).trans (r' v (mem_inter.2 ⟨a, m⟩)).symm
      · exact (held_pub m (k v a)).trans (held_pub m (k v a)).symm
    · obtain ⟨-, t, ht, u, l, hu⟩ := (h i).2.2 v a
      refine down u (l.mem (mem_inter.1 ht).2) ?_ v hu
      clear hu
      induction l with
      | refl => exact (r t ht).trans (r' t ht).symm
      | tail _ s ih => exact down _ s.1 ih _ s.2.2.2
theorem chainsBind : ChainsBind := fun _ _ e P h L d => by
  refine ⟨fun v l l' a b q => ?_, fun _ _ _ => rfl⟩
  have q := e.injective q
  cases v <;> simp only [chains, forest, dag, Bool.false_eq_true, false_and, if_false] at a b q <;> (try split_ifs at a b q) <;>
    rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rcases l' with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp_all
end Vrf.Hash.Graph
