import LubyRackoffSix.Middle.Occurring

/-!
# Trees of classes (the first half of Lemma 6.7)

To explain why a switching fails, we grow a tree of `l`-classes from `t` and another from `j`. This file treats one tree:
how it grows by a tie or a jump, and that any two of its queries are the ends of a fork.
-/

noncomputable section
namespace LubyRackoffSix

variable {G H ι : Type} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] [Group G] {w : Words ι G H}

variable (w) in
/-- The situation just before the equation between `t` and `j` is imposed. -/
structure Scene where
  (t j : ι) (X : ι → G) (Y : ι → H)
  earlier : j < t
  collide : Y t = Y j
  distinct : Distinct w.r Y
  config : w.IsConfiguration Y t X

namespace Scene
variable (s : Scene w)

/-- The elements `g₀` and `g₁`. -/
abbrev g : Bool → G := w.offset s.t s.j s.X

/-- A set of queries that no tie leaves: a union of clusters. -/
def Closed (U : Set ι) : Prop := ∀ u v, w.Tied s.Y s.t u v → (u ∈ U ↔ v ∈ U)

/-- A tree of `l`-classes, which grows from `t` if `side` is `false` and from `j` otherwise. -/
structure Tree (side : Bool) where
  /-- The queries of its classes. -/
  queries : Set ι
  /-- Where it enters its classes. -/
  entries : Set (ι × G)
  /-- Its edges. -/
  steps : Multiset (Step ι G)
  /-- The cluster of `v` was reached at the end `g (ε v)` of a swap. -/
  ε : ι → Bool
  root_mem : anchor s.t s.j side ∈ queries
  classes : ∀ u v, w.l u = w.l v → u ∈ queries → v ∈ queries
  ε_root : ε (anchor s.t s.j side) = side
  ε_side : side = true → ∀ v, ε v = true
  ε_tied : ∀ u v, w.Tied s.Y s.t u v → ε u = ε v
  ties : ∀ u i, .tie u i ∈ steps → u ∈ queries ∧ i ∈ queries ∧ u < s.t ∧ i < s.t
  jumps : ∀ e i v, .jump e i v ∈ steps → side = false ∧ i ∈ queries ∧ ε i = e
  spans : w.Spans (allowedTypes side) (anchor s.t s.j side, w.r (anchor s.t s.j side)) steps entries
  /-- The chain to `v` has the value `X v · g (ε v)⁻¹`. -/
  reaches : ∀ v ∈ queries, ∃ x ∈ entries, w.l x.1 = w.l v ∧ w.slide x v = (v, s.X v * (s.g (ε v))⁻¹)

variable {s} {side : Bool} {u i v v' : ι}

theorem slide_eq (same : w.l u = w.l v) (c : G) : w.slide (u, s.X u * c) v = (v, s.X v * c) := by
  have tie := s.config.1 u (Finset.mem_univ _) v (Finset.mem_univ _) same
  simp only [Words.slide, mul_assoc (w.a v), ← mul_assoc (w.a u)⁻¹, tie]
  simp [mul_assoc]

variable (s) in
/-- The tree with one class. -/
def seedling (side : Bool) : s.Tree side where
  queries := {v | w.l (anchor s.t s.j side) = w.l v}
  entries := {(anchor s.t s.j side, w.r (anchor s.t s.j side))}
  steps := 0
  ε _ := side
  root_mem := rfl
  classes _ _ e h := Eq.trans h e
  ε_root := rfl
  ε_side h _ := h
  ε_tied _ _ _ := rfl
  ties := by simp
  jumps := by simp
  spans := Words.spans_root
  reaches v hv := ⟨_, rfl, hv, by rw [← slide_eq hv]; simp [Words.offset]⟩

namespace Tree
variable (T : s.Tree side)

/-- The value of the chain that leads to `v`. -/
def value (v : ι) : G := s.X v * (s.g (T.ε v))⁻¹

theorem value_mul (v : ι) : T.value v * s.g (T.ε v) = s.X v := inv_mul_cancel_right _ _

/-- The class of `i` can be attached to the tree by the step `e`. -/
def CanGrow (e : Step ι G) (i : ι) : Prop :=
  ∃ T' : s.Tree side, T'.queries = T.queries ∪ {v | w.l i = w.l v} ∧ T'.steps = e ::ₘ T.steps

private theorem canGrow (hu : u ∈ T.queries) {σ : StepType} (allowed : σ ∈ allowedTypes side)
    (arrives : w.arrive (u, T.value u) i σ = (i, T.value i)) (tie : σ = none → u < s.t ∧ i < s.t)
    (jump : ∀ e, σ = some e → side = false ∧ T.ε i = e) : T.CanGrow (stepTo (u, T.value u) i σ) i := by
  obtain ⟨x, hx, same, (slides : _ = (u, T.value u))⟩ := T.reaches u hu
  refine ⟨{ T with
    queries := T.queries ∪ {v | w.l i = w.l v}
    entries := insert (i, T.value i) T.entries
    steps := stepTo (u, T.value u) i σ ::ₘ T.steps
    root_mem := .inl T.root_mem
    classes := fun u v e => Or.imp (T.classes u v e) (Eq.trans · e)
    ties := fun u' i' mem => ?_
    jumps := fun e i' v mem => ?_
    spans := by simpa only [slides, arrives] using T.spans.grow hx i allowed same
    reaches := ?_ }, rfl, rfl⟩
  · obtain new | old := Multiset.mem_cons.1 mem
    · cases σ <;> cases new
      exact ⟨.inl hu, .inr rfl, tie rfl⟩
    · exact (T.ties _ _ old).imp .inl (.imp_left .inl)
  · obtain new | old := Multiset.mem_cons.1 mem
    · cases σ <;> cases new
      exact (jump _ rfl).imp_right (⟨.inr rfl, ·⟩)
    · exact (T.jumps _ _ _ old).imp_right (.imp_left .inl)
  · rintro v (old | new)
    · exact (T.reaches v old).imp fun _ => .imp_left .inr
    · exact ⟨_, .inl rfl, new, T.ε_tied i v (.inl new) ▸ slide_eq new _⟩

/-- A tree can follow an equation that has already been imposed. -/
theorem canGrow_tie (hu : u ∈ T.queries) (ut : u < s.t) (it : i < s.t) (collide : s.Y u = s.Y i) : T.CanGrow (.tie u i) i := by
  refine T.canGrow (σ := none) hu (by cases side <;> simp [allowedTypes]) ?_ (fun _ => ⟨ut, it⟩) nofun
  have tie := s.config.2 u (Finset.mem_Iio.2 ut) i (Finset.mem_Iio.2 it) collide
  simp only [Words.arrive, value, ite_true, T.ε_tied u i (.inr ⟨ut, it, collide⟩), mul_assoc (w.r i), ← mul_assoc (w.r u)⁻¹, tie]
  simp [mul_assoc]

/-- When its clusters are complete, the tree from `t` can jump to a ball that lies in the way of one of its swaps. -/
theorem canGrow_jump (T : s.Tree false) (closed : s.Closed T.queries) (hu : u ∈ T.queries) (new : i ∉ T.queries) {e : Bool}
    (hit : s.X i = T.value u * s.g e) : T.CanGrow (.jump e i (T.value u)) i := by
  classical
  let T' : s.Tree false := { T with
    ε := fun v => if v ∈ T.queries then T.ε v else e
    ε_root := (ite_eq_left T.root_mem).trans T.ε_root
    ε_side := nofun
    ε_tied := fun u v h => by simp only [closed u v h, T.ε_tied u v h]
    jumps := fun e i v mem => have h := (T.jumps e i v mem).2; ⟨rfl, h.1, (ite_eq_left h.1).trans h.2⟩
    reaches := fun v hv => by simpa only [ite_eq_left hv] using T.reaches v hv }
  have old : T'.value u = T.value u := by simp only [value, T', ite_eq_left hu]
  have label : T'.ε i = e := ite_eq_right new
  rw [← old] at hit ⊢
  refine T'.canGrow (σ := some e) hu (Finset.mem_univ _) ?_ nofun (by simp [label])
  rw [Words.arrive, ite_eq_right nofun, value.eq_1 T' i, label, hit, mul_inv_cancel_right]

variable {C : Multiset (Step ι G)}

/-- Every query of a tree is the end of a chain. -/
theorem exists_chain (hv : v ∈ T.queries) {Q : ι × G → Family (Step ι G)} (h : C ∈ Q (v, T.value v)) :
    ∃ A ≤ T.steps, A + C ∈ w.reaching (allowedTypes side) (anchor s.t s.j side, w.r (anchor s.t s.j side)) Q := by
  obtain ⟨x, hx, same, slides⟩ := T.reaches v hv
  obtain ⟨A, le, chain⟩ := T.spans.chain hx
  exact ⟨A, le, chain.add_mem_reaching same (slides ▸ h)⟩

/-- Any two queries of a tree are the ends of a fork. -/
theorem exists_fork (hv : v ∈ T.queries) (hv' : v' ∈ T.queries) {Q : Accident ι G} (h : C ∈ Q (v, T.value v) (v', T.value v')) :
    ∃ A ≤ T.steps, A + C ∈ w.forks (allowedTypes side) (anchor s.t s.j side) Q := by
  obtain ⟨x, hx, same, slides⟩ := T.reaches v hv
  obtain ⟨x', hx', same', slides'⟩ := T.reaches v' hv'
  obtain ⟨y, A, B, B', stem, left, right, le⟩ := T.spans x hx x' hx'
  refine ⟨_, le, Set.mem_iUnion_of_mem y ?_⟩
  rw [add_assoc, add_assoc]
  exact Set.add_mem_add stem (left.add_mem_reaching same (right.add_mem_reaching same' (slides ▸ slides' ▸ h)))

end Tree
end Scene
end LubyRackoffSix
