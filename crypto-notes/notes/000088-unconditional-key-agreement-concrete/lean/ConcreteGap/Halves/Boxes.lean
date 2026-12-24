import ConcreteGap.Halves.Network
import ConcreteGap.Halves.BoxGraph

/-!
# Gathering a network into boxes

At first each vertex is a box, and each edge is a link. A box with at most two links is merged into a neighbor, unless the
two have more than 20 inputs together. This is the paper's snipping off of leaves and smoothing of paths, with a limit that
keeps the inputs evenly spread. When it stops, every box that lacks a link is next to many redundant inputs.
-/

noncomputable section
namespace ConcreteGap
open Finset Classical

variable {X : Type} [Fintype X]

/-- The graph of boxes, when each vertex `v` is put into the box named `box v`, and the edges in `links` remain. A box is
evaluated at the time of the vertex that names it. -/
def Network.boxGraph (N : Network X) (box : X → X) (links : Finset (X × X)) : BoxGraph X (X × X) where
  time := N.time
  links := links
  tail e := box e.1
  head e := box e.2
  gates b := #{v ∈ N.gates | box v = b}
  inputs b := #{v ∈ N.inputs | box v = b}

/-- A way to gather a network into boxes. All links into a box arrive at the same vertex. -/
structure Boxes (N : Network X) where
  box : X → X
  links : Finset (X × X)
  inside : ∀ v, ∀ u ∈ N.args v, box u ≠ box v → (u, v) ∈ links
  one_entrance : ∀ e ∈ links, ∀ f ∈ links, box e.2 = box f.2 → e.2 = f.2
  valid : (N.boxGraph box links).Valid

omit [Fintype X] in
/-- Counting after the box `i` has been renamed to `k`. -/
theorem card_filter_rename {α : Type} {i k : X} (ne : i ≠ k) (s : Finset α) (f : α → X) (b : X) :
    #{a ∈ s | (if f a = i then k else f a) = b} =
      if b = i then 0 else if b = k then #{a ∈ s | f a = i} + #{a ∈ s | f a = k} else #{a ∈ s | f a = b} := by
  simp only [card_filter, ← sum_add_distrib]
  split_ifs
  · exact sum_eq_zero (by grind)
  all_goals exact sum_congr rfl (by grind)

namespace Boxes
variable {N : Network X} (B : Boxes N)

/-- The graph of boxes. -/
abbrev graph : BoxGraph X (X × X) := N.boxGraph B.box B.links

/-- Each vertex by itself. -/
instance : Nonempty (Boxes N) := by
  refine ⟨id, {e | e.1 ∈ N.args e.2}, fun v u h _ => by simpa using h, fun _ _ _ _ => id, N.time_injective,
    fun e he => (N.time_lt _ _ (mem_filter.1 he).2).le, fun v => .inr ?_⟩
  set G := N.boxGraph id {e | e.1 ∈ N.args e.2}
  have incoming : G.inDegree v = #(N.args v) := by
    show #{e ∈ ({e | e.1 ∈ N.args e.2} : Finset (X × X)) | e.2 = v} = _
    exact card_nbij' Prod.fst (·, v) (fun _ => by grind) (fun _ => by simp) (fun _ => by grind) fun _ _ => rfl
  have outgoing : G.outDegree v = #{w | v ∈ N.args w} := by
    show #{e ∈ ({e | e.1 ∈ N.args e.2} : Finset (X × X)) | e.1 = v} = _
    exact card_nbij' Prod.snd (v, ·) (fun _ => by grind) (fun _ => by simp) (fun _ => by grind) fun _ _ => rfl
  have alone (s : Finset X) : #{u ∈ s | u = v} = if v ∈ s then 1 else 0 := by rw [card_filter, sum_ite_eq']
  have gates : G.gates v = _ := alone N.gates
  have inputs : G.inputs v = _ := alone N.inputs
  simp only [N.mem_gates, N.mem_inputs, ← card_eq_zero] at gates inputs
  have := N.card_args v
  have := N.degree_le v
  split_ifs at gates inputs <;> omega

/-- The link `e` joins the boxes `i` and `k`, in some direction. -/
def Joins (e : X × X) (i k : X) : Prop := (B.box e.1 = i ∧ B.box e.2 = k) ∨ (B.box e.1 = k ∧ B.box e.2 = i)

/-- The box `i` could be evaluated at the time of the box `k`. -/
def CanMove (i k : X) : Prop :=
  ∀ e ∈ B.links, (B.box e.2 = i → N.time (B.box e.1) ≤ N.time k) ∧ (B.box e.1 = i → N.time k ≤ N.time (B.box e.2))

/-- Merging a box into a neighbor removes a link. -/
theorem exists_merged {e : X × X} {i k : X} (he : e ∈ B.links) (joins : B.Joins e i k) (ne : i ≠ k)
    (move : B.CanMove i k) (only : ∀ f ∈ B.links, B.box f.2 = i → f = e) (small : B.graph.inDegree i + B.graph.outDegree i ≤ 2)
    (light : B.graph.inputs i + B.graph.inputs k ≤ 20) : ∃ B' : Boxes N, #B'.links < #B.links := by
  let box v := if B.box v = i then k else B.box v
  have incoming : B.graph.inDegree i ≤ 1 :=
    card_le_card (t := {e}) fun f hf => mem_singleton.2 (only f (mem_filter.1 hf).1 (mem_filter.1 hf).2)
  have ends : box e.1 = k ∧ box e.2 = k := by grind [Joins]
  refine ⟨⟨box, B.links.erase e, fun v u reads differ => ?_, fun f hf g hg same => ?_, N.time_injective,
    fun f hf => ?_, fun b => ?_⟩, card_erase_lt_of_mem he⟩
  · exact mem_erase.2 ⟨by grind, B.inside v u reads (by grind)⟩
  · rw [mem_erase] at hf hg
    exact B.one_entrance f hf.2 g hg.2
      ((ite_eq_right (mt (only f hf.2) hf.1)).symm.trans (same.trans (ite_eq_right (mt (only g hg.2) hg.1))))
  · have forward : N.time (B.box f.1) ≤ N.time (B.box f.2) := B.valid.forward f (mem_of_mem_erase hf)
    have := move f (mem_of_mem_erase hf)
    show N.time (box f.1) ≤ N.time (box f.2)
    grind
  have erased (f : X × X → X) (h : f e = k) :
      #{a ∈ B.links.erase e | f a = b} + (if b = k then 1 else 0) = #{a ∈ B.links | f a = b} := by
    rw [card_filter, card_filter, ← sum_erase_add _ _ he, h]
    simp only [eq_comm]
  set G := N.boxGraph box (B.links.erase e)
  let merged (n : X → ℕ) := if b = i then 0 else if b = k then n i + n k else n b
  have inDegree : G.inDegree b + (if b = k then 1 else 0) = merged B.graph.inDegree :=
    (erased (box ·.2) ends.2).trans (card_filter_rename ne _ _ b)
  have outDegree : G.outDegree b + (if b = k then 1 else 0) = merged B.graph.outDegree :=
    (erased (box ·.1) ends.1).trans (card_filter_rename ne _ _ b)
  have gates : G.gates b = merged B.graph.gates := card_filter_rename ne _ _ b
  have inputs : G.inputs b = merged B.graph.inputs := card_filter_rename ne _ _ b
  have linked : 0 < B.graph.inDegree i + B.graph.outDegree i ∧ 0 < B.graph.inDegree k + B.graph.outDegree k := by
    have : 0 < B.graph.inDegree (B.box e.2) := card_pos.2 ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
    have : 0 < B.graph.outDegree (B.box e.1) := card_pos.2 ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
    rcases joins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have shape (v) : IsBox (B.graph.inDegree v) (B.graph.outDegree v) (B.graph.gates v) (B.graph.inputs v) := B.valid.isBox v
  have hi := shape i
  have hk := shape k
  have hb := shape b
  simp only [merged] at inDegree outDegree gates inputs
  unfold IsBox at hi hk hb ⊢
  split_ifs at inDegree outDegree gates inputs <;> omega

/-- A link leaves every box but that of the output, namely from its last vertex. -/
theorem exists_leaving (v : X) (ne : B.box v ≠ B.box N.output) :
    ∃ e ∈ B.links, B.box e.1 = B.box v ∧ B.box e.2 ≠ B.box v := by
  obtain ⟨u, hu, last⟩ := exists_max_image {u | B.box u = B.box v} N.time ⟨v, by simp⟩
  have hu := (mem_filter.1 hu).2
  obtain ⟨w, reads⟩ := N.exists_reader u (by grind)
  have outside : B.box w ≠ B.box v := fun h => (N.time_lt w u reads).not_ge (last w (by simpa using h))
  exact ⟨(u, w), B.inside w u reads (by grind), hu, outside⟩

/-- If no link can be removed, a box that lacks a link has a neighbor with which it would be too heavy. -/
theorem exists_heavy_neighbor (fewest : ∀ B' : Boxes N, ¬#B'.links < #B.links) {i : X} (ne : i ≠ B.box N.output)
    (lacks : B.graph.defect i ≠ 0) : ∃ e ∈ B.links, ∃ k, B.Joins e i k ∧ 20 < B.graph.inputs i + B.graph.inputs k := by
  have shape : IsBox (B.graph.inDegree i) (B.graph.outDegree i) (B.graph.gates i) (B.graph.inputs i) := B.valid.isBox i
  unfold IsBox at shape
  unfold BoxGraph.defect at lacks
  obtain ⟨v, hv⟩ : ∃ v, B.box v = i := by
    obtain pos | pos : 0 < B.graph.inputs i ∨ 0 < B.graph.inDegree i := by omega
    all_goals exact (card_pos.1 pos).elim fun _ h => ⟨_, (mem_filter.1 h).2⟩
  obtain ⟨out, hout, leaves, elsewhere⟩ := hv ▸ B.exists_leaving v (hv ▸ ne)
  have mem_out : out ∈ ({e ∈ B.links | B.box e.1 = i} : Finset _) := mem_filter.2 ⟨hout, leaves⟩
  have outgoing : 0 < B.graph.outDegree i := card_pos.2 ⟨out, mem_out⟩
  have forward (e) (he : e ∈ B.links) : N.time (B.box e.1) ≤ N.time (B.box e.2) := B.valid.forward e he
  suffices ∃ e ∈ B.links, ∃ k, B.Joins e i k ∧ i ≠ k ∧ B.CanMove i k ∧ ∀ f ∈ B.links, B.box f.2 = i → f = e by
    obtain ⟨e, he, k, joins, ne, move, only⟩ := this
    exact ⟨e, he, k, joins, not_le.1 fun light =>
      (B.exists_merged he joins ne move only (by omega) light).elim fewest⟩
  by_cases entered : ∃ e ∈ B.links, B.box e.2 = i
  · -- The box has one link in and one link out. It joins the box before it.
    obtain ⟨e, he, enters⟩ := entered
    have incoming : 0 < B.graph.inDegree i := card_pos.2 ⟨e, mem_filter.2 ⟨he, enters⟩⟩
    have one_in := card_le_one.1 (by omega : B.graph.inDegree i ≤ 1) e (mem_filter.2 ⟨he, enters⟩)
    have one_out := card_le_one.1 (by omega : B.graph.outDegree i ≤ 1) out mem_out
    refine ⟨e, he, _, .inr ⟨rfl, enters⟩, fun loop => elsewhere ?_, fun f hf => ⟨fun h => ?_, fun h => ?_⟩,
      fun f hf h => (one_in f (mem_filter.2 ⟨hf, h⟩)).symm⟩
    · rwa [one_out e (mem_filter.2 ⟨he, loop.symm⟩)]
    · rw [one_in f (mem_filter.2 ⟨hf, h⟩)]
    · exact (enters ▸ forward e he).trans (h ▸ forward f hf)
  · -- Nothing enters the box. It joins the first box that reads it.
    obtain ⟨e, he, first⟩ := exists_min_image {e ∈ B.links | B.box e.1 = i} (fun e => N.time (B.box e.2)) ⟨out, mem_out⟩
    obtain ⟨he, tail⟩ := mem_filter.1 he
    exact ⟨e, he, _, .inl ⟨tail, rfl⟩, fun h => entered ⟨e, he, h.symm⟩,
      fun f hf => ⟨fun h => (entered ⟨f, hf, h⟩).elim, fun h => first f (mem_filter.2 ⟨hf, h⟩)⟩,
      fun f hf h => (entered ⟨f, hf, h⟩).elim⟩

end Boxes

/-- **The boxes of a network.** Few links are lacking, unless many inputs are redundant. A box that lacks one or two links
has, with a neighbor, at least 13 redundant inputs, and no box is counted in this way more than three times. -/
theorem Network.exists_boxes (N : Network X) :
    ∃ B : Boxes N, 13 * ∑ v, B.graph.defect v ≤ 6 * ∑ v, B.graph.redundancy v + 39 := by
  obtain ⟨B, -, fewest⟩ := (measure fun B : Boxes N => #B.links).wf.has_min Set.univ Set.univ_nonempty
  refine ⟨B, ?_⟩
  have heavy {i} := B.exists_heavy_neighbor (i := i) fun B' => fewest B' trivial
  have shape : ∀ v, IsBox (B.graph.inDegree v) (B.graph.outDegree v) (B.graph.gates v) (B.graph.inputs v) := B.valid.isBox
  set G := B.graph
  let own v := if G.defect v = 0 then 0 else G.redundancy v
  let before v := ∑ e ∈ G.links with G.head e = v, G.redundancy (G.tail e)
  let behind v := ∑ e ∈ G.links with G.tail e = v, G.redundancy (G.head e)
  have charge (v) : 13 * G.defect v ≤ 2 * (own v + before v + behind v) + if v = B.box N.output then 39 else 0 := by
    have shape := shape v
    unfold IsBox at shape
    by_cases full : G.defect v = 0
    · omega
    split_ifs with output
    · unfold BoxGraph.defect
      omega
    obtain ⟨e, he, k, joins, heavy⟩ := heavy output full
    have : 0 < G.inDegree v + G.outDegree v ∧ G.redundancy k ≤ before v + behind v := by
      rcases joins with ⟨tail, rfl⟩ | ⟨rfl, head⟩
      · have mem : e ∈ ({e ∈ G.links | G.tail e = v} : Finset _) := mem_filter.2 ⟨he, tail⟩
        exact ⟨Nat.add_pos_right _ (card_pos.2 ⟨e, mem⟩),
          le_add_left (single_le_sum (f := fun e => G.redundancy (G.head e)) (by simp) mem)⟩
      · have mem : e ∈ ({e ∈ G.links | G.head e = v} : Finset _) := mem_filter.2 ⟨he, head⟩
        exact ⟨Nat.add_pos_left (card_pos.2 ⟨e, mem⟩) _,
          le_add_right (single_le_sum (f := fun e => G.redundancy (G.tail e)) (by simp) mem)⟩
    rw [show own v = G.redundancy v from ite_eq_right full]
    have four (v) : G.capacity v ≤ 4 := by grind [BoxGraph.capacity]
    have := four v
    have := four k
    unfold BoxGraph.defect BoxGraph.redundancy at *
    omega
  have by_box (f : X × X → X) :
      ∑ e ∈ G.links, G.redundancy (f e) = ∑ v, #{e ∈ G.links | f e = v} * G.redundancy v := by
    simp [← sum_fiberwise' G.links f G.redundancy]
  have thrice : ∑ v, (own v + before v + behind v) ≤ ∑ v, 3 * G.redundancy v := by
    have tails : ∑ v, before v = ∑ v, G.outDegree v * G.redundancy v := (sum_fiberwise _ _ _).trans (by_box G.tail)
    have heads : ∑ v, behind v = ∑ v, G.inDegree v * G.redundancy v := (sum_fiberwise _ _ _).trans (by_box G.head)
    rw [sum_add_distrib, sum_add_distrib, tails, heads, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    calc own v + G.outDegree v * G.redundancy v + G.inDegree v * G.redundancy v
        = ((if G.defect v = 0 then 0 else 1) + G.outDegree v + G.inDegree v) * G.redundancy v := by
          simp only [own]
          split_ifs <;> ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by have := shape v; grind [IsBox, BoxGraph.defect])
  have total := sum_le_sum fun v (_ : v ∈ univ) => charge v
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq', ite_eq_left (mem_univ _)] at total
  rw [← mul_sum] at thrice
  omega

end ConcreteGap
