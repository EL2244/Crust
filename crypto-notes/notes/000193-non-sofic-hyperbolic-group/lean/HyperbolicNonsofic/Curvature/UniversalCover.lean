import HyperbolicNonsofic.Curvature.Rewriting

/-!
# The universal cover

The universal cover of a finite complex has one copy of the spanning tree for each element of the fundamental group.
This file checks that it is simply connected, which needs no curvature, and that it inherits negative curvature.
-/

namespace HyperbolicNonsofic

/-- The same label on every sheet, as an element of a wreath product. -/
def constantLabel {Γ Λ : Type} [Group Γ] [Group Λ] : Γ →* Γ ≀ᵣ Λ :=
  .mk' (fun g => ⟨fun _ => g, 1⟩) fun g h => by ext <;> simp

namespace TriangleComplex

variable {V Γ Λ : Type} [Group Γ] [Group Λ] {Y : TriangleComplex V} {T : SimpleGraph V}

/-- The labels `c` are `1` on the edges of `T`. -/
def TrivialOn (Y : TriangleComplex V) (T : SimpleGraph V) (c : V → V → Γ) : Prop :=
  ∀ ⦃u v⦄, Y.Arc u v → T.Adj u v → c u v = 1

/-- On a forest, any labels come from a function on the vertices. -/
theorem exists_potential_on_forest [Fintype V] (Y : TriangleComplex V) (forest : T.IsAcyclic) (c : V → V → Γ) :
    ∃ t : V → Γ, ∀ ⦃u v⦄, Y.Arc u v → T.Adj u v → t u * c u v = t v := by
  classical
  suffices ∀ s : Finset (V × V), ∃ t : V → Γ, ∀ u v, (u, v) ∈ s → Y.Arc u v → T.Adj u v → t u * c u v = t v from
    (this .univ).imp fun t h u v => h u v (Finset.mem_univ _)
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert e s _ ih =>
    obtain ⟨a, b⟩ := e
    obtain ⟨t, ht⟩ := ih
    by_cases hab : Y.Arc a b ∧ T.Adj a b
    swap
    · exact ⟨t, by grind⟩
    -- Correct the function on the far side of the new edge.
    let T' := T.deleteEdges {s(a, b)}
    refine ⟨fun x => if T'.Reachable x b then t a * c a b * (t b)⁻¹ * t x else t x, fun u v mem arc adj => ?_⟩
    by_cases new : (u, v) = (a, b)
    · cases new
      simp [T', SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 forest adj)]
    have adj' : T'.Adj u v :=
      SimpleGraph.deleteEdges_adj.2 ⟨adj, by have := hab.1.asymm; simp only [Set.mem_singleton_iff, Sym2.eq_iff]; grind⟩
    have side : T'.Reachable u b ↔ T'.Reachable v b := ⟨adj'.symm.reachable.trans, adj'.reachable.trans⟩
    simp only [side, ← ht u v ((Finset.mem_insert.1 mem).resolve_left new) arc adj]
    split_ifs <;> simp only [mul_assoc]

/-- `Λ` is the fundamental group of `Y`: it has a generator `γ u v` for each edge, and its only relations are that the
edges of the spanning tree `T` and the boundaries of the triangles are trivial. -/
structure Presentation (Y : TriangleComplex V) (T : SimpleGraph V) (Λ : Type) [Group Λ] where
  γ : V → V → Λ
  spanning : T ≤ Y.graph
  isTree : T.IsTree
  isCocycle : Y.IsCocycle γ
  trivialOn : Y.TrivialOn T γ
  generates : ∀ H : Subgroup Λ, (∀ u v, Y.Arc u v → γ u v ∈ H) → ∀ l, l ∈ H
  exists_hom : ∀ {Γ : Type} [Group Γ] {c : V → V → Γ}, Y.IsCocycle c → Y.TrivialOn T c →
    ∃ f : Λ →* Γ, ∀ ⦃u v⦄, Y.Arc u v → f (γ u v) = c u v

namespace Presentation

variable (P : Y.Presentation T Λ) {u v w : V} {a b c : V × Λ}

/-- The universal cover. The lift of the edge `uv` from the sheet `j` ends on the sheet `j * γ u v`. -/
def cover : TriangleComplex (V × Λ) where
  type a := Y.type a.1
  Tri a b c := Y.Tri a.1 b.1 c.1 ∧ b.2 = a.2 * P.γ a.1 b.1 ∧ c.2 = b.2 * P.γ b.1 c.1
  tri_rotate := fun ⟨h, hb, hc⟩ =>
    ⟨h.rotate, hc, by rw [hc, hb, mul_assoc, mul_assoc, ← mul_assoc (P.γ _ _), P.isCocycle h, mul_one]⟩
  type_succ h := Y.type_succ h.1
  exists_tri a :=
    let ⟨v, w, h⟩ := Y.exists_tri a.1
    ⟨(v, a.2 * P.γ a.1 v), (w, a.2 * P.γ a.1 v * P.γ v w), h, rfl, rfl⟩

theorem arc_cover : P.cover.Arc a b ↔ Y.Arc a.1 b.1 ∧ b.2 = a.2 * P.γ a.1 b.1 :=
  ⟨fun ⟨_, h, e, _⟩ => ⟨h.arc₁₂, e⟩, fun ⟨⟨w, h⟩, e⟩ => ⟨(w, b.2 * P.γ b.1 w), h, e, rfl⟩⟩

/-- The neighbours of a vertex lie over distinct vertices. -/
theorem eq_of_adj (hb : P.cover.graph.Adj a b) (hc : P.cover.graph.Adj a c) (e : b.1 = c.1) : b = c := by
  refine Prod.ext e ?_
  obtain hb | hb := hb <;> obtain hc | hc := hc <;> rw [arc_cover] at hb hc <;> rw [e] at hb
  · rw [hb.2, hc.2]
  · exact (hb.1.asymm hc.1).elim
  · exact (hb.1.asymm hc.1).elim
  · exact mul_right_cancel (hb.2.symm.trans hc.2)

theorem negativelyCurved_cover (h : Y.NegativelyCurved) : P.cover.NegativelyCurved := by
  have second {v a a' b b'} (h : P.cover.Tri v a b) (h' : P.cover.Tri v a' b') : a.1 = a'.1 → a = a' :=
    P.eq_of_adj h.arc₁₂.adj h'.arc₁₂.adj
  have third {v a a' b b'} (h : P.cover.Tri v a b) (h' : P.cover.Tri v a' b') : b.1 = b'.1 → b = b' :=
    P.eq_of_adj (.inr h.arc₃₁) (.inr h'.arc₃₁)
  refine ⟨fun v _ _ _ _ h₁ h₂ h₃ h₄ => ?_, fun v hv _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · exact (h.nonpositive v.1 h₁.1 h₂.1 h₃.1 h₄.1).imp (second h₁ h₂) (third h₂ h₃)
  · exact (h.no_hexagon v.1 hv h₁.1 h₂.1 h₃.1 h₄.1 h₅.1 h₆.1).imp (second h₁ h₂) <| .imp (second h₃ h₄) <|
      .imp (second h₅ h₆) <| .imp (third h₂ h₃) <| .imp (third h₄ h₅) (third h₆ h₁)

theorem connected_cover : P.cover.graph.Connected := by
  obtain ⟨o⟩ := P.isTree.connected.nonempty
  -- Each sheet is connected through its copy of the tree.
  have sheet (u v j) : P.cover.graph.Reachable (u, j) (v, j) := by
    refine (P.isTree.connected.1 u v).imp (P := fun v => P.cover.graph.Reachable (u, j) (v, j))
      (fun a b adj r => r.trans (SimpleGraph.Adj.reachable ?_)) .rfl
    exact Or.imp (fun h => P.arc_cover.2 ⟨h, by simp [P.trivialOn h adj]⟩)
      (fun h => P.arc_cover.2 ⟨h, by simp [P.trivialOn h adj.symm]⟩) (P.spanning adj)
  let H : Subgroup Λ :=
    { carrier := {l | ∀ j, P.cover.graph.Reachable (o, j) (o, j * l)}
      one_mem' := by simp
      mul_mem' := fun {l _} h h' j => mul_assoc j l _ ▸ (h j).trans (h' _)
      inv_mem' := fun {l} h j => by simpa using (h (j * l⁻¹)).symm }
  have all := P.generates H fun u v h j =>
    ((sheet o u j).trans ((P.arc_cover (b := (v, _))).2 ⟨h, rfl⟩).adj.reachable).trans (sheet v o _)
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨(o, 1), fun (v, l) => (one_mul l ▸ all l 1).trans (sheet o v l)⟩

/-- Labels on the edges of the cover, as labels in the wreath product on the edges of the complex. These record how an
edge permutes the sheets and what label each of its lifts carries. For `Γ = ℤ/2` they are the paper's permutations
(4.3). -/
def descend (c : V × Λ → V × Λ → Γ) (u v : V) : Γ ≀ᵣ Λ := ⟨fun j => c (u, j⁻¹) (v, j⁻¹ * P.γ u v), P.γ u v⟩

/-- Equation (4.4). -/
theorem descend_around {c : V × Λ → V × Λ → Γ} {z : V → V → V → Γ}
    (hc : ∀ ⦃a b d⦄, P.cover.Tri a b d → c a b * c b d * c d a = z a.1 b.1 d.1) (h : Y.Tri u v w) :
    P.descend c u v * P.descend c v w * P.descend c w u = constantLabel (z u v w) := by
  refine RegularWreathProduct.ext (funext (inv_surjective.forall.2 fun j => ?_)) (P.isCocycle h)
  have lift : P.cover.Tri (u, j) (v, j * P.γ u v) (w, j * P.γ u v * P.γ v w) := ⟨h, rfl, rfl⟩
  have closes : j = j * P.γ u v * P.γ v w * P.γ w u := lift.rotate.2.2
  simpa [descend, constantLabel, ← mul_assoc, ← closes] using hc lift

/-- A function on the vertices of the cover can be used to make any labels trivial on all copies of the tree. -/
theorem exists_gauge [Fintype V] (c : V × Λ → V × Λ → Γ) :
    ∃ t : V × Λ → Γ, Y.TrivialOn T (P.descend fun a b => t a * c a b * (t b)⁻¹) := by
  choose t ht using fun j => Y.exists_potential_on_forest P.isTree.isAcyclic fun u v => c (u, j) (v, j)
  refine ⟨fun a => t a.2 a.1, fun u v arc adj => ?_⟩
  ext j <;> simp [descend, P.trivialOn arc adj, ht _ arc adj]

/-- A cocycle on the cover descends to a homomorphism from `Λ` to the wreath product, whose labels are a potential. -/
theorem simplyConnected_cover [Fintype V] : P.cover.SimplyConnected where
  connected := P.connected_cover
  exists_potential {Γ} _ {c} hc := by
    obtain ⟨t, trivial⟩ := P.exists_gauge c
    have around ⦃a b d⦄ (h : P.cover.Tri a b d) :
        t a * c a b * (t b)⁻¹ * (t b * c b d * (t d)⁻¹) * (t d * c d a * (t a)⁻¹) = 1 := by
      simpa [mul_assoc] using congrArg (t a * · * (t a)⁻¹) (hc h)
    obtain ⟨f, hf⟩ := P.exists_hom (fun _ _ _ => P.descend_around (z := fun _ _ _ => 1) around) trivial
    have shift : ∀ l, (f l).right = l :=
      P.generates ((RegularWreathProduct.rightHom.comp f).eqLocus (.id Λ)) fun u v h =>
        congrArg RegularWreathProduct.right (hf h)
    refine ⟨fun a => (f a.2).left 1 * t a, fun (u, j) (v, _) h => ?_⟩
    obtain ⟨arc, rfl : _ = j * P.γ u v⟩ := P.arc_cover.1 h
    simp [hf arc, shift, descend, mul_assoc]

end Presentation

end HyperbolicNonsofic.TriangleComplex
