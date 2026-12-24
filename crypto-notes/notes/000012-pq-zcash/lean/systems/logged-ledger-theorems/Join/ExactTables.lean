import Join.MixedNodeSizes
/-! The tables of Lemma S2.4 with their layouts named and both directions kept: a table asks Check and φ, and no more. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
namespace LoggedLedger.NarrowNodeRig.Rig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof
variable {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] {T : Rig B K' C.K ι} {D : Std C} {R0 : Kit (bytes C)}
  {hR : R0.h = hB T.sy T.P.p} {r0 : (bytes C).Rec} {p : Plan E B C.K Gc Gs Cs Sp Tg rowP}
/-- The five kinds of slot at j = 31. -/
theorem Kind.exact {ts} (k : T.Kind K1 D hR r0 p ts) (δ δ' c) (b0 : (bytes C).Body) : ∃ (Φ sl : _) (s : Tabled (bytesB T.sy T.P.p D R0 hR) ts Φ
    (T.grid T.p1 c) T.κ.linearIndependent ((k.tab.keep δ δ').Γ (T.grid T.p1 0) T.κ.linearIndependent) sl), s.lay = k.lay ∧ s.has.Exact ∧
    ∀ l (y : Fin ts.length → _), Φ l y ↔ ∀ i j, (y i).2.1 = (y j).2.1 := by
  rw [show (k.tab.keep δ δ').Γ (T.grid T.p1 0) T.κ.linearIndependent = (k.tab.keep δ δ').Γ (T.grid T.p1 c) T.κ.linearIndependent by
    generalize k.tab.keep δ δ' = t; rfl]
  have one : ∀ {id : C.Ty} (y : Fin [id].length → (bytes C).Port), True ↔ ∀ i j, (y i).2.1 = (y j).2.1 := fun y =>
    ⟨fun _ i j => by rw [show i = j from Subsingleton.elim (α := Fin 1) i j], fun _ => trivial⟩
  rcases k with _ | h | h | ⟨G, cl, hl, o⟩ | ⟨G, P, cl, hl, o⟩
  · obtain ⟨sl, s, x⟩ := T.voided (C := bytes C) (bytesB T.sy T.P.p D R0 hR) r0 c δ δ' b0
    exact ⟨_, sl, s, funext nofun, x, fun _ _ => ⟨fun _ => nofun, fun _ => trivial⟩⟩
  iterate 2
    obtain ⟨sl, s, e, x⟩ := h.tabled r0 c δ δ' b0
    exact ⟨_, sl, s, congrArg Kin.lay e, x, fun _ => one⟩
  · obtain ⟨sl, s, e, x⟩ := G.tabled r0 c δ δ' b0 cl hl o
    exact ⟨_, sl, s, congrArg Kin.lay e, x, fun _ => one⟩
  · obtain ⟨sl, s, e, x⟩ := G.paired P r0 c δ δ' b0 cl hl o
    refine ⟨_, sl, s, congrArg Kin.lay e, x, fun _ y => ⟨fun h i j => ?_, fun h => h _ _⟩⟩
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact h
    | ⟨1, _⟩, ⟨0, _⟩ => exact h.symm
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
end LoggedLedger.NarrowNodeRig.Rig
namespace LoggedLedger.WideNodeRig.Rig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof
variable {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] {T : Rig B K' C.K ι} {D : Std C} {R0 : Kit (bytes C)}
  {hR : R0.h = hB T.sy T.P.p} {r0 : (bytes C).Rec} {p : Plan E B C.K Gc Gs Cs Sp Tg rowP}
/-- The five kinds of slot at j = 35. -/
theorem Kind.exact {ts} (k : T.Kind K1 D hR r0 p ts) (δ δ' c) (b0 : (bytes C).Body) : ∃ (Φ sl : _) (s : Tabled (bytesB T.sy T.P.p D R0 hR) ts Φ
    (T.grid T.p1 c) T.κ.linearIndependent ((k.tab.keep δ δ').Γ (T.grid T.p1 0) T.κ.linearIndependent) sl), s.lay = k.lay ∧ s.has.Exact ∧
    ∀ l (y : Fin ts.length → _), Φ l y ↔ ∀ i j, (y i).2.1 = (y j).2.1 := by
  rw [show (k.tab.keep δ δ').Γ (T.grid T.p1 0) T.κ.linearIndependent = (k.tab.keep δ δ').Γ (T.grid T.p1 c) T.κ.linearIndependent by
    generalize k.tab.keep δ δ' = t; rfl]
  have one : ∀ {id : C.Ty} (y : Fin [id].length → (bytes C).Port), True ↔ ∀ i j, (y i).2.1 = (y j).2.1 := fun y =>
    ⟨fun _ i j => by rw [show i = j from Subsingleton.elim (α := Fin 1) i j], fun _ => trivial⟩
  rcases k with _ | h | h | ⟨G, cl, hl, o⟩ | ⟨G, P, cl, hl, o⟩
  · obtain ⟨sl, s, x⟩ := T.voided (C := bytes C) (bytesB T.sy T.P.p D R0 hR) r0 c δ δ' b0
    exact ⟨_, sl, s, funext nofun, x, fun _ _ => ⟨fun _ => nofun, fun _ => trivial⟩⟩
  iterate 2
    obtain ⟨sl, s, e, x⟩ := h.tabled r0 c δ δ' b0
    exact ⟨_, sl, s, congrArg Kin.lay e, x, fun _ => one⟩
  · obtain ⟨sl, s, e, x⟩ := G.tabled r0 c δ δ' b0 cl hl o
    exact ⟨_, sl, s, congrArg Kin.lay e, x, fun _ => one⟩
  · obtain ⟨sl, s, e, x⟩ := G.paired P r0 c δ δ' b0 cl hl o
    refine ⟨_, sl, s, congrArg Kin.lay e, x, fun _ y => ⟨fun h i j => ?_, fun h => h _ _⟩⟩
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact h
    | ⟨1, _⟩, ⟨0, _⟩ => exact h.symm
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
/-- With them, the merge proofs of j = 31 in a slot of j = 35. -/
theorem Mix.exact {x ts Γ lay} (m : T.Mix K1 x D hR r0 p ts Γ lay) (c) (b0 : (bytes C).Body) : ∃ (Φ sl : _)
    (s : Tabled (bytesB T.sy T.P.p D R0 hR) ts Φ (T.grid T.p1 c) T.κ.linearIndependent Γ sl), s.lay = lay ∧ s.has.Exact ∧
    ∀ l (y : Fin ts.length → _), Φ l y ↔ ∀ i j, (y i).2.1 = (y j).2.1 := by
  have e : ∀ t : Tab B C.K (Fin 1640) (Fin 243) (List (bytes C).Rec) (Cell 35) Sc,
    t.Γ (S := T.NN T.p1) (T.grid T.p1 0) T.κ.linearIndependent = t.Γ (S := T.NN T.p1) (T.grid T.p1 c) T.κ.linearIndependent := fun _ => rfl
  have one : ∀ {id : C.Ty} (y : Fin [id].length → (bytes C).Port), True ↔ ∀ i j, (y i).2.1 = (y j).2.1 := fun y =>
    ⟨fun _ i j => by rw [show i = j from Subsingleton.elim (α := Fin 1) i j], fun _ => trivial⟩
  rcases m with ⟨k, δ, δ'⟩ | ⟨h, δ, δ'⟩ | ⟨h, δ, δ'⟩
  · exact k.exact δ δ' c b0
  · obtain ⟨u, s, y, z⟩ := four31 (hR := hR) r0 h δ δ' c b0
    rw [e]; exact ⟨_, u, s, y, z, fun _ => one⟩
  · obtain ⟨u, s, y, z⟩ := one31 (hR := hR) r0 h δ δ' c b0
    rw [e]; exact ⟨_, u, s, y, z, fun _ => one⟩
end LoggedLedger.WideNodeRig.Rig
