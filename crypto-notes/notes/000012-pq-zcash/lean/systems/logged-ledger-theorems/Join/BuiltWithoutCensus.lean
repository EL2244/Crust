import Join.FourTypeKitWorks
/-! Built without a census: any kit on bytes whose nodes are the four and the one of the format, with fixed weights for their lists. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.NarrowNodeRig
namespace Rig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof
variable {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] (T : Rig B K' C.K ι) (D : Std C) {R0 : Kit (bytes C)}
  (hR : R0.h = hB T.sy T.P.p) (r0 : (bytes C).Rec) (p : Plan E B C.K Gc Gs Cs Sp Tg rowP)
variable (K1) in
/-- The five lists; a group's calls and hints lie in any distinct cells. -/
inductive Kind : List C.Ty → Type 1
  | void : Kind []
  | four {ch sl ev ls id} (h : T.IsFour ch sl ev ls D R0 id) : Kind [id]
  | one {κ1 : Fin 4 → K1} {ch ev c0 id} (h : T.IsOne κ1 ch ev c0 D R0 id) : Kind [id]
  | grp {id} (G : T.Grp D hR id) (cl : ((G.one r0).wires (G.neat1 r0)).Ca ↪ Cell 31) (hl : G.Q × Fin 7 ↪ Cell 31 × Fin 68)
      (out : ∀ x y, cl y ≠ (hl x).1) : Kind [id]
  | pair {id id'} {W : p.Reading 4096 7 C.Hd (bytes C).Port (bytes C).Msg Str C.Chal} (G : T.Grp D hR id) (P : T.App D hR W id')
      (cl : ((G.two P r0).wires (G.neat2 P r0)).Ca ↪ Cell 31) (hl : G.Q × Fin 7 ↪ Cell 31 × Fin 68) (out : ∀ x y, cl y ≠ (hl x).1) : Kind [id, id']
variable {T D hR r0 p}
noncomputable def Kind.tab : ∀ {ts}, T.Kind K1 D hR r0 p ts → Tab B C.K (Fin 1640) (Fin 243) (List (bytes C).Rec) (Cell 31) Sc
  | _, .void => T.void (C := bytes C) (bytesB T.sy T.P.p D R0 hR) r0
  | _, .four h => (((h.kin r0).wires (h.neat r0)).tab (h.tests r0)).cells (h.cells r0)
  | _, .one h => (((h.kin r0).wires (h.neat r0)).tab (h.tests r0)).cells (h.cells r0)
  | _, .grp G cl hl _ => ((G.one r0).wires (G.neat1 r0)).tabH (G.tests1 r0) cl hl
  | _, .pair G P cl hl _ => ((G.two P r0).wires (G.neat2 P r0)).tabH (G.tests2 P r0) cl hl
theorem Kind.tab_grp {id} {G : T.Grp D hR id} {cl hl o} : (Kind.grp (K1 := K1) (p := p) G cl hl o).tab =
    ((G.one r0).wires (G.neat1 r0)).tabH (G.tests1 r0) cl hl := rfl
theorem Kind.tab_pair {id id' W} {G : T.Grp D hR id} {P : T.App D hR W id'} {cl hl o} : (Kind.pair (K1 := K1) (p := p) G P cl hl o).tab =
    ((G.two P r0).wires (G.neat2 P r0)).tabH (G.tests2 P r0) cl hl := rfl
variable (T K1 D hR r0 p) in
/-- Γ is the table of the list ts, with any weights on fixed zeros. -/
def Lists (ts : List C.Ty) (Γ : List (bytes C).Rec → T.N0.Gam) : Prop :=
  ∃ (k : T.Kind K1 D hR r0 p ts) (δ δ' : _), Γ = (k.tab.keep δ δ').Γ (T.grid T.p1 0) T.κ.linearIndependent
theorem Lists.tabled {ts Γ} (h : T.Lists K1 D hR r0 p ts Γ) (c) (b0 : (bytes C).Body) : ∃ Φ sl, Nonempty (Tabled (bytesB T.sy T.P.p D R0 hR) ts Φ
    (T.grid T.p1 c) T.κ.linearIndependent Γ sl) ∧ ∀ l (y : ℕ → _), (Φ l fun j => y j) → 1 < ts.length → (y 0).2.1 = (y 1).2.1 := by
  obtain ⟨k, δ, δ', rfl⟩ := h
  rw [show (k.tab.keep δ δ').Γ (T.grid T.p1 0) T.κ.linearIndependent = (k.tab.keep δ δ').Γ (T.grid T.p1 c) T.κ.linearIndependent by
    generalize k.tab.keep δ δ' = t; rfl]
  rcases k with _ | h | h | ⟨G, cl, hl, o⟩ | ⟨G, P, cl, hl, o⟩
  · obtain ⟨sl, s, -⟩ := T.voided (C := bytes C) (bytesB T.sy T.P.p D R0 hR) r0 c δ δ' b0
    exact ⟨_, sl, ⟨s⟩, nofun⟩
  iterate 2
    obtain ⟨sl, s, -⟩ := h.tabled r0 c δ δ' b0
    exact ⟨_, sl, ⟨s⟩, fun _ _ _ x => absurd x (lt_irrefl 1)⟩
  · obtain ⟨sl, s, -⟩ := G.tabled r0 c δ δ' b0 cl hl o
    exact ⟨_, sl, ⟨s⟩, fun _ _ _ x => absurd x (lt_irrefl 1)⟩
  · obtain ⟨sl, s, -⟩ := G.paired P r0 c δ δ' b0 cl hl o
    exact ⟨_, sl, ⟨s⟩, fun _ _ x _ => x⟩
variable (S : Kit (bytes C)) (kind : C.Ty → Lf (bytes C) ⊕ Nd (bytes C) 63 402) (emb : C.Ty → (Fin (63 + 1) × Fin (402 + 1) → C.K) → C.Word)
/-- Words of 64 x 403; phi: the two members of a list have one pc. The slices are the extractor's. -/
noncomputable abbrev sized (slice : C.Ty → C.Hd → C.Sl → List (bytes C).Rec → ℕ → C.Word → (bytes C).Body) : Kit (bytes C) :=
  {S with rd := fun _ => ⟨63, 402, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, kind := kind, emb := emb, slice := slice
          φ := fun id hd c l _ Ω => 1 < l.length → (slice id hd c l 0 Ω).y.2.1 = (slice id hd c l 1 Ω).y.2.1}
variable (T K1 D hR r0 p) (r : NRow) (π : C.Ty → C.Hd → C.Sl → ℝ) (ap : C.Ty → Prop)
/-- Built, with fixed weights for the lists in place of Laid; sizes, points and draws are the rig's. R0 may be the kit itself. -/
structure Drawn : Prop where
  fields : Fintype.card K' = 2 ^ 32 ∧ Fintype.card K1 = 2 ^ 64
  same : ∀ x b, (framed R0 D.w).sys.Check x b → (sized S kind emb S.slice).sys.Check x b
  types : ∀ id, let R := sized S kind emb S.slice; let law := S.law id
    (¬ ap id ∧ ∃ (Z : Tip (bytes C) F2 B) (ρ : _), R.Pay r id Z ρ) ∨ (ap id ∧ ∃ A : Signer (bytes C) B, R.Appr id A) ∨ S.ℓ id = 65536 ∧ ∃ ev Γ,
    (∀ cl c, S.ev cl c = ev cl) ∧ (∀ hd, ∀ c ∈ S.slots id, T.Lists K1 D hR r0 p (S.types id hd c) (Γ hd c)) ∧
    ((∃ ch sl, let N := T.node ch sl ev Γ; kind id = .inr (N.nd law (S.ε id)) ∧ S.ε id = four.ε ∧ S.b id = four.b ∧ #(S.slots id) ≤ 4 ∧
      Coins4 N law) ∨
    ∃ (κ1 : Fin 4 → K1) (ch : _), let N := T.lone κ1 ch ev Γ; kind id = .inr (N.nd law (S.ε id)) ∧ S.ε id = one.ε ∧ S.b id = one.b ∧
      #(S.slots id) ≤ 1 ∧ Coins1 N law)
  inj : (∀ id, Function.Injective (S.encLeaf id)) ∧ (∀ id k, Function.Injective (S.encNode id k)) ∧
    Function.Injective S.en ∧ ∀ id, Function.Injective (emb id)
  lk : 2 ^ 256 ≤ Fintype.card C.Link
  pi : (sized S kind emb S.slice).Pi π r.a (32 / 33) (2 ^ 14)
  heads : let R := sized S kind emb S.slice; ∀ id hd, ¬ R.leaf id → R.allowed id hd → ∑ s ∈ R.slots id, π id hd s ≤ 2 ^ 14 ∧ ∀ s ∈ R.slots id,
    (8 ≤ π id hd s ∧ ∃ j, R.leaf j ∧ ¬ ap j ∧ (R.types id hd s = [j] ∨ ∃ j', R.types id hd s = [j, j'] ∧ R.leaf j' ∧ ap j')) ∨
    (R.types id hd s = [] ∧ π id hd s = 0) ∨ ∃ j, R.types id hd s = [j] ∧ ¬ R.leaf j ∧ 9 ≤ π id hd s
  read : let R := sized S kind emb S.slice; ∀ id hd s, (if ∃ j ∈ R.types id hd s, R.leaf j then r.dL else r.dN).Fits R id hd s ∧
    Function.Injective (R.rl id hd s).z1 ∧ Function.Injective (R.rl id hd s).z2 ∧ Function.Injective (R.rl id hd s).z3
  wd : 402 + 1 ≤ r.K
  wb : S.wb = r.wb ∧ r.W 64 ≤ S.W ∧ 0 < S.W'
end Rig
namespace Full
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg]
  (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow) (δ : Li → List (bytes T.car).Rec → Sc → (Cell 31 × Fin 68 → B) →ₗ[B] K)
  (δ' : Li → List (bytes T.car).Rec → Fin 2 → (Cell 31 × Fin 68 → B) →ₗ[F2] K)
set_option maxHeartbeats 800000 in
theorem lists (li : Li) : T.Lists (C := T.car) K1 T.std (R0 := T.R0 r) rfl T.r0 T.p li.ts (T.gam r δ δ' li) := by
  have e : ∀ ts (k : T.Kind (C := T.car) K1 T.std (R0 := T.R0 r) rfl T.r0 T.p ts), T.tab r li = k.tab →
    T.Lists (C := T.car) K1 T.std (R0 := T.R0 r) rfl T.r0 T.p ts (T.gam r δ δ' li) := fun _ k e => ⟨k, δ li, δ' li, by rw [← e, gam]⟩
  cases li
  exacts [e [] .void ((tab.eq_1 T r).trans (by rfl)), e [.four] (.four (T.is4 r (fun _ _ => 0) fun _ _ _ _ _ _ => T.b0)) ((tab.eq_2 T r).trans (by rfl)),
    e [.one] (.one (T.is1 r (fun _ _ => 0) fun _ _ _ _ _ _ => T.b0)) ((tab.eq_3 T r).trans (by rfl)),
    e [.grp] (.grp (T.G r) (Kin.cellsP _ _ _ (T.fit1 r)) hints (Kin.apartP _ _ _ (T.fit1 r))) ((tab.eq_4 T r).trans (by exact .symm Rig.Kind.tab_grp)),
    e [.grp, .app] (.pair (T.G r) (T.Ap r) (Kin.cellsP _ _ _ (T.fit2 r)) hints (Kin.apartP _ _ _ (T.fit2 r)))
      ((tab.eq_5 T r).trans (by exact .symm Rig.Kind.tab_pair))]
/-- The kit of four types is Drawn. -/
theorem drawn (k : r.Holds) (K0 : 402 + 1 ≤ r.K) (sl) : let S := framed (T.kit r (T.gam r δ δ') sl) T.std.w
    T.Drawn (C := T.car) K1 T.std (R0 := T.R0 r) rfl T.r0 T.p S S.kind S.emb r T.wt (· = .app) := by
  obtain ⟨_, b, -⟩ := T.works r k K0 δ δ' (T.Y0 r)
  refine ⟨T.cs, fun _ _ => T.same r _ _ (sl' := sl), ?_, b.inj, b.lk, {b.pi with}, b.heads, b.read, K0, b.wb⟩
  rintro (_ | _ | _ | _)
  · exact .inr (.inr ⟨rfl, id, _, fun _ _ => rfl, fun hd c _ => T.lists r δ δ' (hd.1 c).2.2, .inl ⟨_, _, rfl, rfl, rfl, le_rfl, (T.coins (T.gam r δ δ')).1⟩⟩)
  · exact .inr (.inr ⟨rfl, id, _, fun _ _ => rfl, fun hd c _ => T.lists r δ δ' (hd.1 c).2.2, .inr ⟨_, _, rfl, rfl, rfl, le_rfl, (T.coins (T.gam r δ δ')).2⟩⟩)
  · exact .inl ⟨nofun, T.tp r, KitInstances.ρ0, {T.pay r (T.gam r δ δ') sl k with}⟩
  · exact .inr (.inl ⟨rfl, (T.appr r (T.gam r δ δ') sl).imp fun _ a => {a with}⟩)
end Full
end LoggedLedger.NarrowNodeRig
