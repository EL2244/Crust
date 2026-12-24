import LubyRackoffSix.Middle.Trees

/-!
# Every failure has a witness (Lemma 6.7)

Grow the trees from `t` and from `j` for as long as they stay disjoint and their steps stay independent. Suppose that no
witness occurs. Then no two of their queries are related, so any further tie would be independent, and both trees are unions
of clusters. Then any further jump would be independent too, so the tree from `t` contains every ball that its swaps touch.
Its values form the set `B` of a successful switching.
-/

noncomputable section
namespace LubyRackoffSix.Scene
open Words

variable {G H ι : Type} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
variable [Group G] [Group H] [Fintype G] [Fintype H] {w : Words ι G H}
variable {s : Scene w} {side side' : Bool} {u i v v' : ι} {C : Multiset (Step ι G)} {Q : Accident ι G}

variable (s) in
/-- Some witness occurs. -/
def Witnessed : Prop := w.Occurs s.Y s.t s.j s.X (w.witnesses s.t s.j)

/-- The steps `C`, the collision of `t` and `j`, and the steps of the two trees all hold and are independent. -/
def IndependentOf (C : Multiset (Step ι G)) (T : s.Tree side) (T' : s.Tree side') : Prop :=
  w.HoldByChance s.Y s.t s.j s.X (C + .tie s.t s.j ::ₘ (T.steps + T'.steps))

/-- Two disjoint trees whose steps hold and are independent. -/
structure Growing (T : s.Tree side) (T' : s.Tree side') : Prop where
  disjoint : Disjoint T.queries T'.queries
  chance : w.HoldByChance s.Y s.t s.j s.X (.tie s.t s.j ::ₘ (T.steps + T'.steps))

/-- The first of two such trees cannot be made larger. -/
structure Stuck (T : s.Tree side) (T' : s.Tree side') : Prop extends Growing T T' where
  maximal : ∀ T₂ : s.Tree side, Growing T₂ T' → ¬T.queries ⊂ T₂.queries

theorem Growing.symm {T : s.Tree side} {T' : s.Tree side'} (h : Growing T T') : Growing T' T :=
  ⟨h.disjoint.symm, add_comm T.steps _ ▸ h.chance⟩

/-- The search ends. -/
theorem exists_stuck (noWitness : ¬s.Witnessed) : ∃ (T : s.Tree false) (T' : s.Tree true), Stuck T T' ∧ Stuck T' T := by
  have first : w.HoldByChance s.Y s.t s.j s.X (.tie s.t s.j ::ₘ 0) :=
    holdByChance_zero.tie s.collide (w.r s.t = ·) rfl (fun e => s.earlier.ne' (s.distinct.eq e s.collide)) (by simp)
  have start : Growing (s.seedling false) (s.seedling true) :=
    ⟨Set.disjoint_left.2 fun v h h' => noWitness ⟨0, .sameClass ⟨Eq.trans h (Eq.symm h'), rfl⟩, first⟩, first⟩
  obtain ⟨⟨T, T'⟩, (growing : Growing T T'), largest⟩ := Set.Finite.exists_maximalFor'
    (fun x : s.Tree false × s.Tree true => (x.1.queries, x.2.queries)) {x | Growing x.1 x.2} (Set.toFinite _) ⟨(_, _), start⟩
  exact ⟨T, T', ⟨growing, fun T₂ h more => more.2 (@largest (T₂, T') h ⟨more.1, le_rfl⟩).1⟩,
    ⟨growing.symm, fun T₂ h more => more.2 (@largest (T, T₂) h.symm ⟨le_rfl, more.1⟩).2⟩⟩

/-- An independent step of a tree that is stuck leads to a query that has been reached already. -/
theorem Stuck.reached {T : s.Tree side} {T' : s.Tree side'} (h : Stuck T T') {e : Step ι G} (grows : T.CanGrow e i)
    (fresh : IndependentOf {e} T T') : i ∈ T.queries ∪ T'.queries := by
  obtain ⟨T₂, queries, steps⟩ := grows
  by_contra new
  refine h.maximal T₂ ⟨Set.disjoint_left.2 fun v hv hv' => ?_, ?_⟩
    (queries ▸ ⟨fun _ => .inl, fun sub => new (.inl (sub (.inr rfl)))⟩)
  · obtain old | same := queries ▸ hv
    exacts [h.disjoint.notMem_of_mem_left old hv', new (.inr (T'.classes v i (Eq.symm same) hv'))]
  · rwa [steps, Multiset.cons_add, Multiset.cons_swap, ← Multiset.singleton_add]

variable {T : s.Tree false} {T' : s.Tree true}

/-! ## Accidents give witnesses -/

theorem Growing.independent_zero {T : s.Tree side} {T' : s.Tree side'} (h : Growing T T') : IndependentOf 0 T T' := by
  simpa only [IndependentOf, zero_add] using h.chance

theorem IndependentOf.symm {T : s.Tree side} {T' : s.Tree side'} (h : IndependentOf C T T') : IndependentOf C T' T := by
  rwa [IndependentOf, add_comm T'.steps]

theorem IndependentOf.path (h : IndependentOf C T T') (hv : v ∈ T.queries) (hv' : v' ∈ T'.queries)
    (kind : ∀ {S}, S ∈ w.paths s.t s.j Q → w.Witness s.t s.j S) (accident : C ∈ Q (v, T.value v) (v', T'.value v')) :
    s.Witnessed := by
  obtain ⟨B, hB, right⟩ := T'.exists_chain hv' accident
  obtain ⟨A, hA, both⟩ := T.exists_chain hv (Q := fun y => w.reaching _ _ (Q y)) right
  refine ⟨_, kind both, h.mono ?_⟩
  rw [Multiset.add_cons, Multiset.cons_le_cons_iff, ← add_assoc, add_comm]
  exact add_le_add le_rfl (add_le_add hA hB)

theorem IndependentOf.fork {T : s.Tree side} {T' : s.Tree side'} (h : IndependentOf C T T') (hv : v ∈ T.queries)
    (hv' : v' ∈ T.queries) (kind : ∀ {S}, S ∈ w.forks (allowedTypes side) (anchor s.t s.j side) Q → w.Witness s.t s.j S)
    (accident : C ∈ Q (v, T.value v) (v', T.value v')) : s.Witnessed := by
  obtain ⟨A, hA, fork⟩ := T.exists_fork hv hv' accident
  refine ⟨_, kind fork, h.mono ?_⟩
  rw [Multiset.add_cons, Multiset.cons_le_cons_iff, add_comm]
  exact add_le_add le_rfl (hA.trans le_self_add)

/-! ## If no witness occurs -/

variable (noWitness : ¬s.Witnessed)
include noWitness

/-- No two queries of the trees are related. -/
theorem Growing.unrelated (h : Growing T T') : Set.InjOn w.r (T.queries ∪ T'.queries) := by
  refine fun v hv v' hv' e => by_contra fun ne => noWitness ?_
  obtain hv | hv := hv <;> obtain hv' | hv' := hv'
  · exact h.independent_zero.fork hv hv' (.relatedFork _) ⟨⟨ne, e⟩, rfl⟩
  · exact h.independent_zero.path hv hv' .relatedPath ⟨⟨ne, e⟩, rfl⟩
  · exact h.independent_zero.path hv' hv .relatedPath ⟨⟨Ne.symm ne, e.symm⟩, rfl⟩
  · exact h.symm.independent_zero.fork hv hv' (.relatedFork _) ⟨⟨ne, e⟩, rfl⟩

/-- So a tie that leaves either tree is independent of the steps so far. -/
theorem Growing.independent_tie (h : Growing T T') {U : Set ι} (either : U = T.queries ∨ U = T'.queries) (inside : u ∈ U)
    (outside : i ∉ U) (ut : u < s.t) (it : i < s.t) (collide : s.Y u = s.Y i) : IndependentOf {.tie u i} T T' := by
  have roots : s.t ∈ T.queries ∧ s.j ∈ T'.queries := ⟨T.root_mem, T'.root_mem⟩
  have disjoint := Set.disjoint_left.1 h.disjoint
  -- The only tie at `t` leads to `j`, so `t` is counted on the side of `j`.
  refine h.chance.tie_leaving (A := {v | v < s.t ∧ v ∈ U ∨ v = s.t ∧ s.j ∈ U}) s.distinct collide (h.unrelated noWitness)
    (fun v hv => ?_) (.inl ⟨ut, inside⟩) (by simp [outside, it.ne]) fun v v' mem => ?_
  · simp only [Set.mem_ofPred_eq, Set.mem_union] at hv ⊢
    grind
  · have := T.ties v v'
    have := T'.ties v v'
    have := s.earlier
    have := lt_irrefl s.t
    simp only [Multiset.mem_cons, Multiset.mem_add, Step.tie.injEq, Set.mem_ofPred_eq, Set.mem_union] at mem ⊢
    grind

variable (stuck : Stuck T T') (stuck' : Stuck T' T)
include stuck stuck'

/-- Both trees are unions of clusters: a tie would either make one of them grow, or close a cycle. -/
theorem closed : s.Closed T.queries ∧ s.Closed T'.queries := by
  have follows {side} (T : s.Tree side) (h : ∀ u i, u < s.t → i < s.t → s.Y u = s.Y i → u ∈ T.queries → i ∈ T.queries) :
      s.Closed T.queries := by
    rintro u i (e | ⟨ut, it, e⟩)
    exacts [⟨T.classes u i e, T.classes i u e.symm⟩, ⟨h u i ut it e, h i u it ut e.symm⟩]
  have left : s.Closed T.queries := follows T fun u i ut it e hu => by_contra fun hi =>
    have fresh := stuck.independent_tie noWitness (.inl rfl) hu hi ut it e
    noWitness (fresh.path hu ((stuck.reached (T.canGrow_tie hu ut it e) fresh).resolve_left hi) .cycle rfl)
  refine ⟨left, follows T' fun u i ut it e hu => by_contra fun hi => ?_⟩
  have fresh := stuck.independent_tie noWitness (.inr rfl) hu hi ut it e
  exact stuck.disjoint.notMem_of_mem_left
    ((left u i (.inr ⟨ut, it, e⟩)).2 ((stuck'.reached (T'.canGrow_tie hu ut it e) fresh.symm).resolve_left hi)) hu

/-- An equation between `g₀` and `g₁` is independent of the steps: move `t` with all the clusters that were reached at
`g₀`. -/
theorem independent_overlap {c c' : G} (h : c * s.g false = c' * s.g true) :
    IndependentOf {.jump true s.t (w.r s.t * c⁻¹ * c')} T T' := by
  have roots e : anchor s.t s.j e ∈ T.queries ∧ T.ε (anchor s.t s.j e) = false ↔ e = false := by
    cases e
    · simp [T.root_mem, T.ε_root]
    · simp [stuck'.disjoint.notMem_of_mem_left T'.root_mem]
  refine stuck.chance.jump ?_ (fun v => v ∈ T.queries ∧ T.ε v = false)
    (fun u v tied => by rw [(closed noWitness stuck stuck').1 u v tied, T.ε_tied u v tied])
    ((roots false).2 rfl) (mt (roots true).1 nofun) fun e i v mem => ?_
  · rw [mul_assoc, ← h]
    simp [offset, anchor, mul_assoc]
  · obtain mem | mem : _ ∈ T.steps ∨ _ ∈ T'.steps := by simpa using mem
    · obtain ⟨-, hi, rfl⟩ := T.jumps e i v mem
      simp only [roots, hi, true_and]
    · cases (T'.jumps e i v mem).1

/-- The swaps of the tree from `t` do not overlap. -/
theorem no_overlap (hv : v ∈ T.queries) (hv' : v' ∈ T.queries) : T.value v * s.g false ≠ T.value v' * s.g true := fun h =>
  noWitness ((independent_overlap noWitness stuck stuck' h).fork hv hv' .overlapFork rfl)

/-- A ball that is touched by a swap of the tree from `t` belongs to that tree, and was reached at the same end of a swap. -/
theorem touched (hu : u ∈ T.queries) {e : Bool} (hit : s.X i = T.value u * s.g e) : i ∈ T.queries ∧ T.ε i = e := by
  obtain ⟨left, right⟩ := closed noWitness stuck stuck'
  -- Otherwise the tree could jump to it, and all the clusters outside the trees can be moved.
  have reached : i ∈ T.queries ∪ T'.queries := by_contra fun new => new <| by
    have roots : ∀ e, anchor s.t s.j e ∈ T.queries ∪ T'.queries := Bool.forall_bool.2 ⟨.inl T.root_mem, .inr T'.root_mem⟩
    refine stuck.reached (T.canGrow_jump left hu (mt .inl new) hit) (stuck.chance.jump hit (· ∉ T.queries ∪ T'.queries)
      (fun u v tied => (or_congr (left u v tied) (right u v tied)).not) new (not_not.2 (roots e)) fun e i v mem => ?_)
    have mem : Step.jump e i v ∈ T.steps ∨ Step.jump e i v ∈ T'.steps := by simpa using mem
    exact (iff_of_true (mem.imp (T.jumps e i v · |>.2.1) (T'.jumps e i v · |>.2.1)) (roots e)).not
  obtain hi | hi := reached
  · refine ⟨hi, ?_⟩
    rw [← T.value_mul i] at hit
    have := no_overlap noWitness stuck stuck' hi hu
    have := (no_overlap noWitness stuck stuck' hu hi).symm
    revert hit
    cases T.ε i <;> cases e <;> simp [*]
  · rw [← T'.value_mul i, T'.ε_side rfl] at hit
    cases e
    · exact (noWitness ((independent_overlap noWitness stuck stuck' hit.symm).path hu hi .overlapPath rfl)).elim
    · exact (noWitness (stuck.independent_zero.path hu hi .sameValue ⟨(mul_right_cancel hit).symm, rfl⟩)).elim

omit stuck stuck' in
/-- **Lemma 6.7.** If no witness occurs, then the switching succeeds. -/
theorem switchable : w.Switchable s.Y s.t s.j s.X := by
  obtain ⟨T, T', stuck, stuck'⟩ := exists_stuck noWitness
  have mem e i : s.X i * (s.g e)⁻¹ ∈ T.value '' T.queries ↔ i ∈ T.queries ∧ T.ε i = e :=
    ⟨fun ⟨u, hu, h⟩ => touched noWitness stuck stuck' hu (by rw [h, inv_mul_cancel_right]), fun ⟨hi, h⟩ => ⟨i, hi, h ▸ rfl⟩⟩
  refine ⟨T.value '' T.queries, fun e u v tied => ?_, ?_, fun x ⟨v, hv, h⟩ ⟨v', hv', h'⟩ => ?_, fun e h => ?_⟩
  · rw [mem, mem, (closed noWitness stuck stuck').1 u v tied, T.ε_tied u v tied]
  · simpa [offset, anchor] using (mem false _).2 ⟨T.root_mem, T.ε_root⟩
  · exact no_overlap noWitness stuck stuck' hv hv' (by rw [h, h', inv_mul_cancel_right, inv_mul_cancel_right])
  · exact stuck.disjoint.notMem_of_mem_left ((mem e _).1 h).1 T'.root_mem

end LubyRackoffSix.Scene
