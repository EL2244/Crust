import Mathlib

/-!
# Graphs without long walks

If no walk without backtracking has more than `r` edges, then the graph is a forest, because a cycle could be traversed
again and again. If its degrees are bounded, its trees are small. And it has no more trees of a given diameter than walks
of that length.

The graph of a transcript may have loops and parallel edges, so it is not a `SimpleGraph`.
-/

noncomputable section
namespace OneKey.OnePermutation
open Finset

/-- A multigraph, given by its half-edges. Each half-edge lies at a vertex, and `flip` gives the other half of its edge. -/
structure HalfEdgeGraph (H V : Type) where
  halves : Finset H
  flip : H → H
  vertex : H → V
  flip_flip : ∀ a, flip (flip a) = a
  flip_ne : ∀ a, flip a ≠ a
  flip_mem : ∀ a ∈ halves, flip a ∈ halves

namespace HalfEdgeGraph

variable {H V : Type} (G : HalfEdgeGraph H V)

/-- `G.Walk ℓ a z`: a walk of `ℓ + 1` edges, which never backtracks, sets out along the half-edge `a` and ends at `z`. -/
inductive Walk : ℕ → H → V → Prop
  | single {a} : a ∈ G.halves → Walk 0 a (G.vertex (G.flip a))
  | cons {a b ℓ z} : a ∈ G.halves → G.vertex b = G.vertex (G.flip a) → b ≠ G.flip a → Walk ℓ b z → Walk (ℓ + 1) a z

/-- No walk has more than `r` edges. -/
def Short (r : ℕ) : Prop := ∀ ℓ a z, G.Walk ℓ a z → ℓ < r

/-- A walk, possibly empty, leads from `z` to `z'`. -/
def Joined (z z' : V) : Prop := z = z' ∨ ∃ ℓ a, G.vertex a = z ∧ G.Walk ℓ a z'

/-- The connected components. -/
abbrev Component : Type := Quot fun z z' => ∃ a ∈ G.halves, G.vertex a = z ∧ G.vertex (G.flip a) = z'

/-- The component of a vertex. -/
def component (z : V) : G.Component := Quot.mk _ z

open Classical in
/-- The length of the longest walk in a component, if none is longer than `r`. -/
def diameter (r : ℕ) (T : G.Component) : ℕ :=
  Finset.sup {ℓ ∈ range r | ∃ a z, G.Walk ℓ a z ∧ G.component (G.vertex a) = T} (· + 1)

open Classical in
/-- The half-edges along which a walk of `ℓ + 1` edges sets out. -/
def walks [Fintype H] (ℓ : ℕ) : Finset H := {a | ∃ z, G.Walk ℓ a z}

variable {G} {r ℓ : ℕ} {a : H} {z z' : V}

theorem mem_walks [Fintype H] : a ∈ G.walks ℓ ↔ ∃ z, G.Walk ℓ a z := by simp [walks]

theorem short_of_no_walk [Fintype H] (none : G.walks r = ∅) : G.Short r := fun ℓ a z walk => by
  have ne {ℓ a z} (walk : G.Walk ℓ a z) : ℓ ≠ r := fun eq => notMem_empty a (none ▸ mem_walks.2 ⟨z, eq ▸ walk⟩)
  induction walk with
  | single mem => exact lt_of_le_of_ne r.zero_le (ne (.single mem))
  | cons mem meet onward rest ih => exact lt_of_le_of_ne ih (ne (.cons mem meet onward rest))

/-- Every nonempty set of edges has a leaf. -/
theorem Short.exists_leaf (short : G.Short r) {F : Finset H} (sub : F ⊆ G.halves) (mem : a ∈ F) :
    ∃ a ∈ F, ∀ b ∈ F, G.vertex b = G.vertex (G.flip a) → b = G.flip a := by
  by_contra! endless
  have long (ℓ : ℕ) : ∀ a ∈ F, ∃ z, G.Walk ℓ a z := by
    induction ℓ with
    | zero => exact fun a ha => ⟨_, .single (sub ha)⟩
    | succ ℓ ih =>
      intro a ha
      obtain ⟨b, hb, meet, onward⟩ := endless a ha
      exact (ih b hb).imp fun z => .cons (sub ha) meet onward
  exact (long r a mem).elim fun z walk => lt_irrefl r (short r a z walk)

/-- The graph is a forest: we remove a leaf, and choose its height last. -/
theorem Short.exists_height (short : G.Short r) (c : H → ℤ) (anti : ∀ a, c (G.flip a) = -c a) :
    ∃ φ : V → ℤ, ∀ a ∈ G.halves, φ (G.vertex (G.flip a)) - φ (G.vertex a) = c a := by
  classical
  suffices ∀ F ⊆ G.halves, (∀ a ∈ F, G.flip a ∈ F) →
      ∃ φ : V → ℤ, ∀ a ∈ F, φ (G.vertex (G.flip a)) - φ (G.vertex a) = c a from this _ subset_rfl G.flip_mem
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro sub closed
    obtain rfl | ⟨_, mem⟩ := F.eq_empty_or_nonempty
    · exact ⟨0, by simp⟩
    obtain ⟨a, ha, leaf⟩ := short.exists_leaf sub mem
    obtain ⟨φ, hφ⟩ := ih {b ∈ F | b ≠ a ∧ G.flip b ≠ a} (filter_ssubset.2 ⟨a, ha, by simp⟩)
      ((filter_subset _ _).trans sub) fun b hb => by
        rw [mem_filter] at hb ⊢
        exact ⟨closed b hb.1, hb.2.2, (G.flip_flip b).symm ▸ hb.2.1⟩
    refine ⟨fun z => if z = G.vertex (G.flip a) then φ (G.vertex a) + c a else φ z, fun b hb => ?_⟩
    have apart : G.vertex a ≠ G.vertex (G.flip a) := fun eq => G.flip_ne a (leaf a ha eq).symm
    by_cases same : b = a
    · simp [same, apart]
    by_cases back : b = G.flip a
    · simp [back, G.flip_flip, apart, anti]
    have other : G.flip b ≠ G.flip a := fun eq => same (by rw [← G.flip_flip b, eq, G.flip_flip])
    simp only [ite_eq_right (mt (leaf b hb) back), ite_eq_right (mt (leaf _ (closed b hb)) other)]
    exact hφ b (mem_filter.2 ⟨hb, same, fun eq => back (by rw [← eq, G.flip_flip])⟩)

theorem component_flip (mem : a ∈ G.halves) : G.component (G.vertex (G.flip a)) = G.component (G.vertex a) :=
  (Quot.sound ⟨a, mem, rfl, rfl⟩).symm

/-- An edge put in front of a walk either extends it or cancels its first edge. -/
theorem Joined.cons (mem : a ∈ G.halves) (h : G.Joined (G.vertex (G.flip a)) z) : G.Joined (G.vertex a) z := by
  obtain rfl | ⟨ℓ, b, meet, walk⟩ := h
  · exact .inr ⟨0, a, rfl, .single mem⟩
  obtain rfl | onward := eq_or_ne b (G.flip a)
  · cases walk with
    | single => exact .inl (by rw [G.flip_flip])
    | cons _ meet _ rest => exact .inr ⟨_, _, by rw [meet, G.flip_flip], rest⟩
  · exact .inr ⟨_, a, rfl, .cons mem meet onward walk⟩

theorem joined_of_component_eq (same : G.component z = G.component z') : G.Joined z z' := by
  refine (congrArg (Quot.lift (G.Joined · z') ?_) same).mpr (.inl rfl)
  rintro _ _ ⟨a, mem, rfl, rfl⟩
  exact propext ⟨fun h => .cons (G.flip_mem a mem) ((G.flip_flip a).symm ▸ h), .cons mem⟩

theorem diameter_le (T : G.Component) : G.diameter r T ≤ r := by
  classical
  exact Finset.sup_le fun _ h => mem_range.1 (mem_filter.1 h).1

theorem Short.lt_diameter (short : G.Short r) (walk : G.Walk ℓ a z) : ℓ < G.diameter r (G.component (G.vertex a)) := by
  refine le_sup (f := fun ℓ : ℕ => ℓ + 1) (b := ℓ) ?_
  simp only [mem_filter, mem_range]
  exact ⟨short ℓ a z walk, a, z, walk, rfl⟩

theorem exists_longest {T : G.Component} (ne : G.diameter r T ≠ 0) :
    ∃ ℓ < r, G.diameter r T = ℓ + 1 ∧ ∃ a z, G.Walk ℓ a z ∧ G.component (G.vertex a) = T := by
  have attained (s : Finset ℕ) (ne : s.sup (· + 1) ≠ 0) :=
    s.exists_mem_eq_sup (nonempty_iff_ne_empty.2 fun empty => ne (by rw [empty]; rfl)) (· + 1)
  obtain ⟨ℓ, mem, longest⟩ := attained _ ne
  simp only [mem_filter, mem_range] at mem
  exact ⟨ℓ, mem.1, longest, mem.2⟩

theorem Short.sub_le_diameter (short : G.Short r) {φ : V → ℤ}
    (slow : ∀ a ∈ G.halves, φ (G.vertex (G.flip a)) - φ (G.vertex a) ≤ 1) (same : G.component z = G.component z') :
    φ z' - φ z ≤ G.diameter r (G.component z) := by
  have along {ℓ a z} (walk : G.Walk ℓ a z) : φ z - φ (G.vertex a) ≤ ℓ + 1 := by
    induction walk with
    | single mem => exact slow _ mem
    | cons mem meet _ _ ih =>
      have := slow _ mem
      rw [meet] at ih
      omega
  obtain rfl | ⟨ℓ, a, rfl, walk⟩ := joined_of_component_eq same
  · omega
  · have := along walk
    have := short.lt_diameter walk
    omega

variable [Fintype H]

theorem Short.card_component_le [DecidableEq V] [DecidableEq G.Component] (short : G.Short r) {d : ℕ}
    (degree : ∀ z, #{a | G.vertex a = z} ≤ d) (T : G.Component) :
    #{a | G.component (G.vertex a) = T} ≤ ∑ ℓ ∈ range (r + 1), d ^ (ℓ + 1) := by
  have := Classical.decEq H
  obtain ⟨z, rfl⟩ := Quot.exists_rep T
  obtain ⟨sphere, centre, next⟩ : ∃ sphere : ℕ → Finset H, sphere 0 = ({a | G.vertex a = z} : Finset H) ∧
      ∀ ℓ, sphere (ℓ + 1) = (sphere ℓ).biUnion fun b => {a | G.vertex a = G.vertex (G.flip b)} :=
    ⟨Nat.rec _ fun _ inner => inner.biUnion fun b => {a | G.vertex a = G.vertex (G.flip b)}, rfl, fun _ => rfl⟩
  have few (ℓ : ℕ) : #(sphere ℓ) ≤ d ^ (ℓ + 1) := by
    induction ℓ with
    | zero => simpa only [centre, zero_add, pow_one] using degree z
    | succ ℓ ih =>
      rw [next]
      exact (card_biUnion_le_card_mul _ _ _ fun _ _ => degree _).trans (Nat.mul_le_mul_right d ih)
  have middle (a : H) (eq : G.vertex a = z) : a ∈ sphere 0 := by simp [centre, eq]
  have outward (ℓ : ℕ) (a : H) (inner : G.flip a ∈ sphere ℓ) (a' : H) (eq : G.vertex a' = G.vertex a) :
      a' ∈ sphere (ℓ + 1) := by
    rw [next]
    exact mem_biUnion.2 ⟨_, inner, by simp [G.flip_flip, eq]⟩
  have near {ℓ a z'} (walk : G.Walk ℓ a z') (last : z' = z) : ∀ a', G.vertex a' = G.vertex a → a' ∈ sphere (ℓ + 1) := by
    induction walk with
    | @single a => exact outward 0 a (middle _ last)
    | @cons a _ ℓ _ _ meet _ _ ih => exact outward (ℓ + 1) a (ih last _ meet.symm)
  refine (card_le_card fun a ha => mem_biUnion.2 ?_).trans (card_biUnion_le.trans (sum_le_sum fun ℓ _ => few ℓ))
  obtain eq | ⟨ℓ, b, eq, walk⟩ := joined_of_component_eq (mem_filter.1 ha).2
  · exact ⟨0, mem_range.2 r.succ_pos, middle a eq⟩
  · exact ⟨ℓ + 1, mem_range.2 (Nat.succ_lt_succ (short _ _ _ walk)), near walk rfl a eq.symm⟩

theorem sum_pow_diameter_le [Fintype G.Component] {base : ℝ} (nonneg : 0 ≤ base) :
    ∑ T, (base ^ G.diameter r T - 1) ≤ ∑ ℓ ∈ range r, #(G.walks ℓ) * base ^ (ℓ + 1) := by
  classical
  have split (ℓ : ℕ) : (#(G.walks ℓ) : ℝ) = ∑ T, (#{a ∈ G.walks ℓ | G.component (G.vertex a) = T} : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  simp only [split, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun T _ => ?_
  obtain zero | ne := eq_or_ne (G.diameter r T) 0
  · rw [zero, pow_zero, sub_self]
    exact sum_nonneg fun _ _ => by positivity
  obtain ⟨ℓ, lt, longest, a, z, walk, inside⟩ := exists_longest ne
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_range.2 lt))
  rw [longest]
  exact (sub_le_self _ zero_le_one).trans (le_mul_of_one_le_left (pow_nonneg nonneg _)
    (Nat.one_le_cast.2 (card_pos.2 ⟨a, mem_filter.2 ⟨mem_walks.2 ⟨z, walk⟩, inside⟩⟩)))

end HalfEdgeGraph
end OneKey.OnePermutation
