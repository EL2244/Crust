import OneKey.OnePermutation.Vertices
import OneKey.OnePermutation.HalfEdges
import OneKey.OnePermutation.Cost

/-!
# The first state

The entries in a history are the edges of a graph. If that graph has no walk of `r + 1` edges, then its components,
weighted by their diameters, are a state from which the process can start.
-/

noncomputable section
namespace OneKey.OnePermutation
open Equiv Finset HalfEdgeGraph

variable {n r : ℕ} (k : Fin (r + 1) → Block n) {ω : World (Option Unit) (Block n)} {h : History (Option Unit) (Block n)}

/-- The graph of a history. Its half-edges are the known inputs of `P`, `P⁻¹`, `E` and `E⁻¹`. -/
def graphOf (c : Consistent ω h) : HalfEdgeGraph (Port n) (Vertex k) where
  halves := {a | a.2 ∈ inputs (table h a.1)}
  flip a := (a.1.inv, ω.perm a.1 a.2)
  vertex := vertexOf k
  flip_flip a := by simp
  flip_ne a eq := a.1.inv_ne (congrArg Prod.fst eq)
  flip_mem a ha := mem_filter.2
    ⟨mem_univ _, mem_inputs.2 ⟨a.2, mem_table_inv.2 ((c.contains a.1).mem_of_mem_inputs (mem_filter.1 ha).2)⟩⟩

/-- The cipher queries, each as the input of its first round and the output of its last. -/
def queriesOf (h : History (Option Unit) (Block n)) : Finset (Block n × Block n) :=
  (table h (none, true)).image fun e => (k 0 + e.1, k (Fin.last r) + e.2)

theorem card_queriesOf : #(queriesOf k h) = #(table h (none, true)) :=
  card_image_of_injective _ fun e e' eq => by simpa [Prod.ext_iff] using eq

theorem isPartialPerm_queriesOf (c : Consistent ω h) : IsPartialPerm (queriesOf k h) := by
  simp only [IsPartialPerm, queriesOf, forall_mem_image, add_right_inj]
  exact (c.contains _).isPartialPerm

/-- A bound on the size of a component. -/
def startSize (r : ℕ) : ℕ := ∑ ℓ ∈ range (r + 1), maxDegree r ^ (ℓ + 1)

/-- An entry of `P` or of `E`, as an edge between an input and an output of `P`. -/
def edgeOf : Option Unit → Block n × Block n → Block n × Block n
  | some _, e => e
  | none, e => (k 0 + e.1, k (Fin.last r) + e.2)

variable {k} (pos : 0 < r) (distinct : InnerDistinct k) (c : Consistent ω h)

theorem half_of_entry {i : Option Unit} {e : Block n × Block n} (he : e ∈ table h (i, true)) :
    ((i, true), e.1) ∈ (graphOf k c).halves ∧
      (graphOf k c).vertex ((i, true), e.1) = (rounds k pos distinct).inp (edgeOf k i e).1 ∧
      (graphOf k c).vertex ((graphOf k c).flip ((i, true), e.1)) = (rounds k pos distinct).out (edgeOf k i e).2 := by
  refine ⟨mem_filter.2 ⟨mem_univ _, mem_inputs.2 ⟨e.2, he⟩⟩,
    congrArg Submodule.Quotient.mk ?_, congrArg Submodule.Quotient.mk ?_⟩
  · cases i <;> simp [side, plain, ciphered, edgeOf]
  · have := c.contains _ e he
    cases i <;> simp [graphOf, side, plain, ciphered, edgeOf, Letter.inv, this]

theorem isForest_start (short : (graphOf k c).Short r) :
    (rounds k pos distinct).IsForest (table h (some (), true)) (queriesOf k h) := by
  intro a b
  let label (i : Option Unit) (e : Block n × Block n) : ℤ := if i = none then b (edgeOf k i e) else a e
  obtain ⟨φ, hφ⟩ := short.exists_height
    (fun p => if p.1.2 then label p.1.1 (p.2, ω.perm p.1 p.2) else -label p.1.1 (ω.perm p.1 p.2, p.2))
    (by rintro ⟨⟨i, _ | _⟩, u⟩ <;> simp [graphOf, Letter.inv, World.perm])
  have rise (i e) (he : e ∈ table h (i, true)) : (rounds k pos distinct).rise φ (edgeOf k i e) = label i e := by
    obtain ⟨mem, tail, head⟩ := half_of_entry pos distinct c he
    rw [Rounds.rise, ← tail, ← head, hφ _ mem]
    simp [c.contains _ e he]
  exact ⟨φ, rise (some ()), forall_mem_image.2 (rise none)⟩

theorem slow_of_tame {φ : Vertex k → ℤ} (tame : (rounds k pos distinct).Tame (table h (some (), true)) (queriesOf k h) φ) :
    ∀ a ∈ (graphOf k c).halves, φ ((graphOf k c).vertex ((graphOf k c).flip a)) - φ ((graphOf k c).vertex a) ≤ 1 := by
  have both (a : Port n) (mem : a ∈ (graphOf k c).halves) (forward : a.1.2 = true) :
      |φ ((graphOf k c).vertex ((graphOf k c).flip a)) - φ ((graphOf k c).vertex a)| ≤ 1 := by
    obtain ⟨⟨i, d⟩, u⟩ := a
    obtain rfl : d = true := forward
    have he := (c.contains (i, true)).mem_of_mem_inputs (u := u) (mem_filter.1 mem).2
    obtain ⟨-, tail, head⟩ := half_of_entry pos distinct c he
    rw [tail, head, abs_le]
    cases i with
    | none => exact tame.query _ (mem_image.2 ⟨_, he, rfl⟩)
    | some => exact (tame.entry _ he).imp_left (le_trans (by omega))
  intro a mem
  cases forward : a.1.2
  · have := (abs_le.1 (both _ ((graphOf k c).flip_mem a mem) (by simp [graphOf, Letter.inv, forward]))).1
    rw [HalfEdgeGraph.flip_flip] at this
    omega
  · exact (abs_le.1 (both a mem forward)).2

/-- A history without long walks gives a state whose total load is bounded by the numbers of its walks. -/
theorem exists_state (short : (graphOf k c).Short r)
    (room : 2 * (#(table h (some (), true)) + r * #(table h (none, true))) ≤ Fintype.card (Block n)) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (S : State (rounds k pos distinct) (queriesOf k h) L (startSize r)),
      S.known = table h (some (), true) ∧ S.todo = queriesOf k h ∧ S.Light ∧
        ∀ base, 0 ≤ base → S.totalLoad base ≤ ∑ ℓ ∈ range r, #((graphOf k c).walks ℓ) * base ^ (ℓ + 1) := by
  have := Classical.decEq (Vertex k)
  have := Classical.decEq (graphOf k c).Component
  have : Finite (Vertex k) := Quotient.finite _
  have := Fintype.ofFinite (graphOf k c).Component
  have size (T) : #{u | (graphOf k c).component ((rounds k pos distinct).inp u) = T} ≤ startSize r := by
    refine le_trans (card_le_card_of_injOn (fun u => ((some (), true), u)) (fun u hu => mem_filter.2 ⟨mem_univ _, ?_⟩)
      fun _ _ _ _ => congrArg Prod.snd) (short.card_component_le (card_ports_le pos) T)
    exact Eq.trans (congrArg _ (congrArg Submodule.Quotient.mk (by simp [side, plain, ciphered]))) (mem_filter.1 hu).2
  have queries (T) : #{e ∈ queriesOf k h | (graphOf k c).component ((rounds k pos distinct).inp e.1) = T} ≤
      startSize r * (graphOf k c).diameter r T := by
    obtain none | ⟨e, he⟩ :=
      Finset.eq_empty_or_nonempty {e ∈ queriesOf k h | (graphOf k c).component ((rounds k pos distinct).inp e.1) = T}
    · rw [none]
      exact Nat.zero_le _
    refine le_trans (le_trans ?_ (size T)) (Nat.le_mul_of_pos_right _ ?_)
    · exact card_le_card_of_injOn Prod.fst (fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩)
        ((isPartialPerm_queriesOf k c).mono (filter_subset _ _)).injOn_fst
    · obtain ⟨mem, rfl⟩ := mem_filter.1 he
      obtain ⟨f, hf, rfl⟩ := mem_image.1 mem
      obtain ⟨half, tail, -⟩ := half_of_entry pos distinct c hf
      exact (short.lt_diameter (.single half)).trans_eq (congrArg _ (congrArg _ tail))
  refine ⟨(graphOf k c).Component, inferInstance, inferInstance, {
    known := table h (some (), true)
    todo := queriesOf k h
    tree := (graphOf k c).component
    weight := (graphOf k c).diameter r
    queries := isPartialPerm_queriesOf k c
    partialPerm := (c.contains _).isPartialPerm
    todo_subset := subset_rfl
    room := by rwa [card_queriesOf]
    computed := by simp
    forest := isForest_start pos distinct c short
    inside := ?_
    balanced := fun φ tame _ _ => short.sub_le_diameter (slow_of_tame pos distinct c tame)
    small := fun T => Nat.add_le_add (size T) ((Nat.mul_le_mul_left _ (queries T)).trans (mul_assoc _ _ _).ge) },
    rfl, rfl, diameter_le, fun _ => sum_pow_diameter_le⟩
  have inside (i e) (he : e ∈ table h (i, true)) : (graphOf k c).component ((rounds k pos distinct).out (edgeOf k i e).2) =
      (graphOf k c).component ((rounds k pos distinct).inp (edgeOf k i e).1) := by
    obtain ⟨mem, tail, head⟩ := half_of_entry pos distinct c he
    rw [← tail, ← head, component_flip mem]
  exact forall_mem_union.2 ⟨inside (some ()), forall_mem_image.2 (inside none)⟩

end OneKey.OnePermutation
