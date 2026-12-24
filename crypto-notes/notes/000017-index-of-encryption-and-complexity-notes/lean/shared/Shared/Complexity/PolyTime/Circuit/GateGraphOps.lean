import Shared.Complexity.Circuit.GateGraphOps
import Shared.Complexity.PolyTime.Circuit.GateGraph

/-! Combining computed graphs of gates: in parallel, one after another, and in a chain. -/

noncomputable section

namespace Complexity

universe u

variable {α : Type u} {e : α → Tree} {ι ι' κ μ G G' I : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (ι' a)]
  [∀ a, Coded (κ a)] [∀ a, Coded (μ a)] [∀ a, Coded (G a)] [∀ a, Coded (G' a)] [∀ a, Coded (I a)]
  {K : Type} [Coded K] [Finite K]

theorem PTime.plug {σ : ∀ a, ι a → ι' a ⊕ F2 ⊕ G' a} {φ : ∀ a, G a → G' a} {w : ∀ a, ι a ⊕ F2 ⊕ G a}
    (hσ : PTime (ext e ι) fun p => σ p.1 p.2) (hφ : PTime (ext e G) fun p => φ p.1 p.2) (hw : PTime e w) :
    PTime e fun a => GateGraph.plug (σ a) (φ a) (w a) := by
  simp only [GateGraph.plug, Sum.map, Function.comp_def, id]
  ptime

theorem UGates.toGraph {s : α → ℕ} {C : ∀ a, Gates (ι a) (κ a) (s a)} (h : UGates e C) :
    UGateGraph e fun a => (C a).toGraph := by
  obtain ⟨size, op, left, right, out⟩ := h
  refine ⟨.fin size, ?_, ?_, out⟩
  · have table : PTime (ext (ext e fun a => Fin (s a)) fun _ => Bool → F2) fun p => (C p.1.1).op p.1.2 := op.weaken
    exact .lam (.const _) (.app _ _ (.app _ _ table (.of_finite fun z : Bool → F2 => z false))
      (.of_finite fun z : Bool → F2 => z true))
  · simp only [Gates.toGraph, Sum.map, Function.comp_def, id]
    ptime

variable [∀ a, Finite (G a)] [∀ a, Finite (G' a)]

theorem UGateGraph.append {N : ∀ a, GateGraph (ι a) (κ a) (G a) K} {M : ∀ a, GateGraph (ι' a) (μ a) (G' a) K}
    (hN : UGateGraph e N) (hM : UGateGraph e M) {σ : ∀ a, ι' a → ι a ⊕ κ a}
    (hσ : PTime (ext e ι') fun p => σ p.1 p.2) : UGateGraph e fun a => (N a).append (M a) (σ a) := by
  obtain ⟨nodes, op, arg, out⟩ := hN
  obtain ⟨nodes', op', arg', out'⟩ := hM
  refine ⟨nodes.sum nodes', ?_, ?_, ?_⟩ <;> simp only [GateGraph.append] <;> ptime [PTime.plug]

theorem UGateGraph.sigma [∀ a, Finite (I a)] {κ G : ∀ a, I a → Type} [∀ a i, Coded (κ a i)] [∀ a i, Coded (G a i)]
    [∀ a i, Finite (G a i)] {N : ∀ a i, GateGraph (ι a) (κ a i) (G a i) K} (hI : Listed e I)
    (h : UGateGraph (ext e I) fun p => N p.1 p.2) : UGateGraph e fun a => GateGraph.sigma (N a) := by
  obtain ⟨nodes, op, arg, out⟩ := h
  have arg' := arg.pull (fun p : Σ a, Σ i, G a i => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ptree_ext_sigma
  have out' := out.pull (fun p : Σ a, Σ i, κ a i => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ptree_ext_sigma
  refine ⟨hI.sigma nodes, op.pull (fun p : Σ a, Σ i, G a i => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ptree_ext_sigma,
    .lam (.const K) (.plug PTime.var.inl ?_ arg'.unlam), .plug PTime.var.inl ?_ out'⟩ <;> ptime

section Chain
variable [∀ a, Finite (κ a)] {n : α → ℕ} {G : ∀ a, Fin (n a) → Type} [∀ a i, Coded (G a i)] [∀ a i, Finite (G a i)]
  {N : ∀ a i, GateGraph (ι a ⊕ κ a) (κ a) (G a i) K}

/-- The wires that carry the state are traced through the successive steps. -/
theorem UGateGraph.state (hn : PTime e n) (hκ : Listed e κ)
    (h : UGateGraph (ext e fun a => Fin (n a)) fun p => N p.1 p.2) :
    PTime (ext e fun _ => ℕ) fun p => GateGraph.state (N p.1) p.2 := by
  have out := h.out
  -- the list of all occurring wires
  let L (a : α) : List ((ι a ⊕ κ a) ⊕ F2 ⊕ Σ i, G a i) := ((allOf (κ a)).map fun j => .inl (.inr j)) ++
    (allOf (Σ _ : Fin (n a), κ a)).map fun p => (GateGraph.sigma (N a)).out p
  have outs := (UGateGraph.sigma (N := N) (.fin hn) h).out
  have hL : PTime e L := by unfold L; ptime
  have mem (a i j) : GateGraph.state (N a) i j ∈ L a := by
    obtain ⟨j', eq⟩ | ⟨p, eq⟩ := GateGraph.state_cases (N := N a) i j <;> rw [eq]
    exacts [List.mem_append_left _ (List.mem_map_of_mem (mem_allOf j')),
      List.mem_append_right _ (List.mem_map_of_mem (mem_allOf p))]
  obtain ⟨c, hc⟩ : PSize (fun p : α × ℕ => e p.1) fun p => GateGraph.state (N p.1) p.2 :=
    .pi (hκ.pull _ .self) ((hL.size.pull _ .self).of_le fun p => size_enc_le_of_mem (mem p.1.1 p.1.2 p.2))
  refine .recurrence_of_small (σ := fun (p : Σ _, ℕ) i => GateGraph.state (N p.1) i)
    (f := fun p i w j => if h : i < n p.1 then GateGraph.plug (Sum.elim (fun v => .inl (.inl v)) w)
      (Sigma.mk ⟨i, h⟩) ((N p.1 ⟨i, h⟩).out j) else w j) (fun _ _ _ => rfl) .var ?_ ?_
    ((((PBound.size (e := e)).add (.const 1)).pow c).pull _ ptree_ext) fun p i _ => hc (p.1, i)
  · simp only [GateGraph.state]
    ptime
  · ptime [PTime.plug]

theorem UGateGraph.chain (hn : PTime e n) (hκ : Listed e κ)
    (h : UGateGraph (ext e fun a => Fin (n a)) fun p => N p.1 p.2) : UGateGraph e fun a => GateGraph.chain (N a) := by
  have state := h.state hn hκ
  obtain ⟨nodes, op, arg, out⟩ := h
  have arg' := arg.pull (fun p : Σ a, Σ i, G a i => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ptree_ext_sigma
  have before : PTime (ext e fun a => Σ i, G a i) fun p => GateGraph.state (N p.1) p.2.1 :=
    state.pull (fun p : Σ a, Σ i, G a i => ⟨p.1, p.2.1⟩) (ptree_ext.node PTree.self.snd.fst)
  have last : PTime e fun a => GateGraph.state (N a) (n a) := state.pull (fun a => ⟨a, n a⟩) hn.ptree_ext
  refine ⟨(Listed.fin hn).sigma nodes, op.pull (fun p : Σ a, Σ i, G a i => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ptree_ext_sigma,
    .lam (.const K) (.plug ?_ ?_ arg'.unlam), last.unlam⟩ <;> ptime

end Chain

end Complexity
