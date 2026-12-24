import ThresholdCircuits.Networks.Heights

/-!
# The networks of the statement

A `Network` with integer entries is the same thing as a drawing in the plane. The segments that connect the
ends of a crossing give a tree along which an index can be sent.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

variable {ι : Type} [Fintype ι] {input output : ι → Plane}

/-- Every network with integer entries is a drawing of the same length. Nodes at the same point merge. -/
theorem Network.IsIntegral.exists_drawing {G : Network input output} (integral : G.IsIntegral) :
    ∃ S y H T, Drawing S (Sum.elim input output) y H T ∧ len dist y = G.length ∧
      ∀ r c, G.value r c = T (Sum.elim c r) := by
  classical
  choose table eq using integral
  let ends (w : Fin G.wires) := (G.place (G.ends w).1, G.place (G.ends w).2)
  let entry (v : Fin G.nodes) (x : (ι ⊕ ι) ⊕ Fin G.wires → Bool) : ℤ :=
    table v (fun w => x (.inr w)) (fun i => x (.inl (.inl i))) fun i => x (.inl (.inr i))
  have reads (v) : DependsOn (entry v) {i | Sees (Sum.elim input output) ends (G.place v) i} := fun x x' h => by
    dsimp only [entry]
    congr 1 <;> funext i
    · exact h _ (i.2.imp (congrArg G.place) (congrArg G.place))
    · exact h _ ((G.place_inputNode i).symm.trans (congrArg _ i.2))
    · exact h _ ((G.place_outputNode i).symm.trans (congrArg _ i.2))
  choose cost node using fun v => Affordable.exists_cost (entry v)
  obtain ⟨c, hc⟩ := Cost.exists_bound cost
  have nodes := Factors.prod univ fun v =>
    .single (mem_image_of_mem G.place (mem_univ v)) ((node v).mono (hc v)) (reads v)
  have net : Net (univ.image G.place) (Sum.elim input output) (loadOf ends) _
      fun x => ∑ z, ∏ v, entry v (Sum.elim x z) :=
    ⟨_, inferInstance, inferInstance, ends, _, le_rfl, nodes, fun _ => rfl⟩
  exact ⟨_, _, _, _, ⟨_, net, le_rfl⟩, by simp [loadOf, length, ends], fun r c => by simp [value, entry, eq]⟩

/-- Every drawing in the plane is a network, with one node at each point. -/
theorem Drawing.exists_network {S y H T} (h : Drawing S (Sum.elim input output) y H T) :
    ∃ G : Network input output, G.IsIntegral ∧ G.length ≤ len dist y ∧ ∀ r c, G.value r c = T (Sum.elim c r) := by
  classical
  obtain ⟨c, net, -⟩ := h
  obtain ⟨P, sub, within⟩ := exists_within (S ∪ univ.image (Sum.elim input output)) y
  obtain ⟨n, ends, rfl⟩ : ∃ (n : ℕ) (ends : Fin n → _), loadOf ends = y :=
    let ⟨W, _, ends, e⟩ := exists_loadOf y; ⟨_, _, ((Fintype.equivFin W).symm.sum_comp _).trans e⟩
  obtain ⟨F, ⟨f, -, reads, eF⟩, eT⟩ := (net.mono (subset_union_left.trans sub) le_rfl le_rfl).on_wires le_rfl within
  have legs (i) : Sum.elim input output i ∈ P := sub (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have wires (w) := within _ (mem_loadOf.2 ⟨w, rfl⟩)
  let e := Fintype.equivFin P
  have at_ {p} {hp : p ∈ P} {v} (h : p = e.symm v) : e ⟨p, hp⟩ = v := by simp [h]
  let extend {α : Type} {p : α → Prop} (x : Subtype p → Bool) (a : α) : Bool := if h : p a then x ⟨a, h⟩ else false
  refine ⟨{
    nodes := _, wires := n
    place := fun v => e.symm v
    ends := fun w => (e ⟨_, (wires w).1⟩, e ⟨_, (wires w).2⟩)
    inputNode := fun i => e ⟨_, legs (.inl i)⟩, outputNode := fun i => e ⟨_, legs (.inr i)⟩
    place_inputNode := by simp, place_outputNode := by simp
    entry := fun v z c r => f (e.symm v) (Sum.elim (Sum.elim (extend c) (extend r)) (extend z)) },
    fun _ _ _ _ => ⟨_, rfl⟩, by simp [Network.length, loadOf], fun r c => ?_⟩
  rw [eT, Int.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [eF, ← prod_coe_sort P, ← e.symm.prod_comp, Int.cast_prod]
  refine prod_congr rfl fun v _ => congrArg (Int.cast : ℤ → ℝ) (reads _ ?_)
  rintro ((i | i) | w) h
  exacts [dite_eq_left (at_ h), dite_eq_left (at_ h), dite_eq_left (Or.imp at_ at_ h)]

/-- Where the bits of a crossing enter and leave. -/
def Crossing.legs (X : Crossing) : (Fin X.n₁ ⊕ Fin X.n₂) ⊕ (Fin X.n₁ ⊕ Fin X.n₂) → Plane :=
  Sum.elim (Sum.elim (fun _ => X.a) fun _ => X.b) (Sum.elim (fun _ => X.c) fun _ => X.d)

/-- Of the segments that connect the ends, those that can be reached from `a` form a connected graph. -/
theorem Crossing.EndsConnectedBy.exists_tree {X : Crossing} {L : ℝ} (h : X.EndsConnectedBy L) :
    ∃ τ S, Spans τ S ∧ len dist τ ≤ L ∧ ∀ i, X.legs i ∈ S := by
  classical
  obtain ⟨segments, rfl, joined⟩ := h
  obtain ⟨P, sub, within⟩ := exists_within {X.a, X.b, X.c, X.d} (segments : Load Plane)
  let reached := Relation.EqvGen (fun u v => (u, v) ∈ segments) X.a
  have edge {u v} (h : (u, v) ∈ segments) : reached u ↔ reached v :=
    ⟨fun r => r.trans _ _ _ (.rel _ _ h), fun r => r.trans _ _ _ (.symm _ _ (.rel _ _ h))⟩
  have start : X.a ∈ P.filter reached := mem_filter.2 ⟨sub (by simp), .refl _⟩
  refine ⟨Multiset.filter (reached ·.1) segments, P.filter reached,
    ⟨fun e he => ?_, fun f hf u hu v hv => ?_, _, start⟩,
    (len_mono (fun _ _ => dist_nonneg) (Multiset.filter_le ..)).trans (by simp [len]), ?_⟩
  · obtain ⟨he, r⟩ := Multiset.mem_filter.1 he
    exact ⟨mem_filter.2 ⟨(within e he).1, r⟩, mem_filter.2 ⟨(within e he).2, (edge he).1 r⟩⟩
  · have same {u v} (h : Relation.EqvGen (fun u v => (u, v) ∈ segments) u v) :
        (reached u ↔ reached v) ∧ (reached u → f u = f v) := by
      induction h with
      | rel u v h => exact ⟨edge h, fun r => hf (u, v) (Multiset.mem_filter.2 ⟨h, r⟩)⟩
      | refl => exact ⟨.rfl, fun _ => rfl⟩
      | symm _ _ _ ih => exact ⟨ih.1.symm, fun r => (ih.2 (ih.1.2 r)).symm⟩
      | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, fun r => (ih.2 r).trans (ih'.2 (ih.1.1 r))⟩
    exact ((same (mem_filter.1 hu).2).2 (.refl _)).symm.trans ((same (mem_filter.1 hv).2).2 (.refl _))
  · rintro ((_ | _) | (_ | _))
    · exact start
    · exact mem_filter.2 ⟨@sub X.b (by simp), joined X.b (by simp)⟩
    · exact mem_filter.2 ⟨@sub X.c (by simp), joined X.c (by simp)⟩
    · exact mem_filter.2 ⟨@sub X.d (by simp), joined X.d (by simp)⟩

end ThresholdCircuits
