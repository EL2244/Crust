import Join.WideSpec
import Join.SealLeaf
import Join.RaidPremises
/-! Drawn.parsed and drawn_named: a drawn node built and its spec with the slices named; named_met: all premises of the latter at once. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.WideNodeRig
namespace Rig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof
variable {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] {T : Rig B K' C.K ι} {D : Std C} {R0 : Kit (bytes C)}
  {hR : R0.h = hB T.sy T.P.p} {r0 : (bytes C).Rec} {p : Plan E B C.K Gc Gs Cs Sp Tg rowP}
/-- The layouts of a list's bodies. -/
noncomputable def Kind.lay : ∀ {ts}, T.Kind K1 D hR r0 p ts → ∀ j : Fin ts.length, Lay (bytesB T.sy T.P.p D R0 hR) ts[j]
  | _, .void => nofun
  | _, .four h => (h.kin r0).lay
  | _, .one h => (h.kin r0).lay
  | _, .grp G _ _ _ => (G.one r0).lay
  | _, .pair G P _ _ _ => (G.two P r0).lay
theorem Kind.laid {ts} (k : T.Kind K1 D hR r0 p ts) (δ δ' c) (b0 : (bytes C).Body) : ∃ (Φ sl : _) (s : Tabled (bytesB T.sy T.P.p D R0 hR) ts Φ
    (T.grid T.p1 c) T.κ.linearIndependent ((k.tab.keep δ δ').Γ (T.grid T.p1 0) T.κ.linearIndependent) sl), s.lay = k.lay ∧
    ∀ l (y : ℕ → _), (Φ l fun j => y j) → 1 < ts.length → (y 0).2.1 = (y 1).2.1 := by
  rw [show (k.tab.keep δ δ').Γ (T.grid T.p1 0) T.κ.linearIndependent = (k.tab.keep δ δ').Γ (T.grid T.p1 c) T.κ.linearIndependent by
    generalize k.tab.keep δ δ' = t; rfl]
  rcases k with _ | h | h | ⟨G, cl, hl, o⟩ | ⟨G, P, cl, hl, o⟩
  · obtain ⟨sl, s, -⟩ := T.voided (C := bytes C) (bytesB T.sy T.P.p D R0 hR) r0 c δ δ' b0
    exact ⟨_, sl, s, funext nofun, nofun⟩
  iterate 2
    obtain ⟨sl, s, e, -⟩ := h.tabled r0 c δ δ' b0
    exact ⟨_, sl, s, congrArg Kin.lay e, fun _ _ _ x => absurd x (lt_irrefl 1)⟩
  · obtain ⟨sl, s, e, -⟩ := G.tabled r0 c δ δ' b0 cl hl o
    exact ⟨_, sl, s, congrArg Kin.lay e, fun _ _ _ x => absurd x (lt_irrefl 1)⟩
  · obtain ⟨sl, s, e, -⟩ := G.paired P r0 c δ δ' b0 cl hl o
    exact ⟨_, sl, s, congrArg Kin.lay e, fun _ _ x _ => x⟩
theorem Lists.laid {ts Γ} (h : T.Lists K1 D hR r0 p ts Γ) (c) (b0 : (bytes C).Body) : ∃ (k : T.Kind K1 D hR r0 p ts) (Φ sl : _)
    (s : Tabled (bytesB T.sy T.P.p D R0 hR) ts Φ (T.grid T.p1 c) T.κ.linearIndependent Γ sl), s.lay = k.lay ∧
    ∀ l (y : ℕ → _), (Φ l fun j => y j) → 1 < ts.length → (y 0).2.1 = (y 1).2.1 := by
  obtain ⟨k, δ, δ', rfl⟩ := h
  exact ⟨k, k.laid δ δ' c b0⟩
variable (S : Kit (bytes C)) (kind : C.Ty → Lf (bytes C) ⊕ Nd (bytes C) 63 454) (emb : C.Ty → (Fin (63 + 1) × Fin (454 + 1) → C.K) → C.Word)
variable (T K1 D hR r0 p) in
/-- In each slot of a node, u spells the bodies, in the layouts of the slot's list, from blocks parsed off the word at the cells of a
table whose weights are the node's own. -/
def Parses (id : C.Ty) (u : C.Hd → C.Sl → List (bytes C).Rec → ℕ → C.Word → (bytes C).Body) : Prop :=
  ((kind id).isLeft ∧ u = S.slice id) ∨ ∃ ev Γ,
  (∃ ch sl, kind id = .inr ((T.node ch sl ev Γ).nd (S.law id) (S.ε id)) ∧ ∀ hd, ∀ c ∈ S.slots id, ∃ (k : T.Kind K1 D hR r0 p (S.types id hd c)) (Φ s : _)
    (t : Tabled (bytesB T.sy T.P.p D R0 hR) _ Φ (T.grid T.p1 (sl c)) T.κ.linearIndependent (Γ hd c) s), t.lay = k.lay ∧
    ∀ l j Ω, u hd c l j (emb id fun z => Ω z.1 z.2) = s l j Ω) ∨
  ∃ (κ1 : Fin 4 → K1) (ch : _), kind id = .inr ((T.lone κ1 ch ev Γ).nd (S.law id) (S.ε id)) ∧ ∀ hd, ∀ c ∈ S.slots id,
    ∃ (k : T.Kind K1 D hR r0 p (S.types id hd c)) (Φ s : _)
    (t : Tabled (bytesB T.sy T.P.p D R0 hR) _ Φ (T.grid1 T.co1) T.κ.linearIndependent (Γ hd c) s), t.lay = k.lay ∧
    ∀ l j Ω, u hd c l j (emb id fun z => Ω z.1 z.2) = s l j Ω
variable {S kind emb} {r : NRow} {π ap}
theorem Drawn.parsed (h : T.Drawn K1 D hR r0 p S kind emb r π ap) {R1 : Kit (bytes C)} {Z : Sponge B C.K (Fin 4)} (Y : Bytes R1.sys Z) :
    ∃ slice, (∀ id, T.Parses K1 D hR r0 p S kind emb id (slice id)) ∧ (sized S kind emb slice).Built K' K1 Y r π ap := by
  have b0 : (bytes C).Body := ⟨default, default, default, default, fun _ => ⟨zero 32, zero_len _⟩, default⟩
  let R2 := fun slice => {sized S kind emb slice with
    φ := fun id hd c l _ Ω => 1 < (S.types id hd c).length → (slice id hd c l 0 Ω).y.2.1 = (slice id hd c l 1 Ω).y.2.1}
  have : ∀ id, ∃ sl, T.Parses K1 D hR r0 p S kind emb id sl ∧ ∀ slice, slice id = sl → let R := sized S kind emb slice
      (¬ ap id ∧ ∃ (Z : Tip (bytes C) F2 B) (ρ : _), R.Pay r id Z ρ) ∨ (ap id ∧ ∃ A : Signer (bytes C) B, R.Appr id A) ∨
      (∃ N : Eight (bytes C) F2 B K' _ _, R.Four Y id N) ∨ ∃ N : One (bytes C) B K1 _ _, R.Lone Y id N := fun id => by
    have iv := Function.leftInverse_invFun (h.inj.2.2.2 id)
    rcases h.types id with ⟨n, Z, ρ, a⟩ | ⟨n, A, a⟩ | ⟨l, ev, Γ, e, t, ⟨ch, sl, k, a, b, c, u⟩ | ⟨κ1, ch, k, a, b, c, u⟩⟩
    · exact ⟨S.slice id, .inl ⟨congrArg Sum.isLeft a.kind, rfl⟩, fun _ _ => .inl ⟨n, Z, ρ, {a with}⟩⟩
    · exact ⟨S.slice id, .inl ⟨congrArg Sum.isLeft a.kind, rfl⟩, fun _ _ => .inr (.inl ⟨n, A, {a with}⟩)⟩
    · choose q Φ s x w y using fun hd c m => (t hd c m).laid (sl c) b0
      refine ⟨fun hd c l j w => if m : c ∈ S.slots id then s hd c m l j (Function.curry (Function.invFun (emb id) w)) else b0,
        .inr ⟨ev, Γ, .inl ⟨ch, sl, k, fun hd c m => ⟨q hd c m, _, _, x hd c m, w hd c m, fun l j Ω => by simp only [dif_pos m, iv _]; rfl⟩⟩⟩, fun slice z =>
        .inr (.inr (.inl ⟨T.node ch sl ev Γ, ⟨rfl, e, fun _ => (Fin.is_lt _).trans_eq l.symm, ⟨a, b, l.le, c⟩, fun hd c m => .inl ?_⟩, k,
          ⟨T.packok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩,
          T.z.injective, T.pk0, u⟩))⟩
      have := census' (R' := R2 slice) (id := id) (hd := hd) (c := c) (wd := fun Ω => emb id fun z => Ω z.1 z.2) (N := T.NN T.p1)
        T.A (x hd c m) (T.NNok _) rfl (T.fixed _ _).1 (T.fixed _ _).2 (fun _ => rfl) h.same rfl
        (fun l j Ω => by simp only [R2, z, dif_pos m, iv _]; rfl) fun l _ Ω => y hd c m l fun j => (slice id hd c l j Ω).y
      exact fun l W q a e => (this l W q a e).imp_right fun f x => f (x.trans_eq ((List.length_map _).symm.trans (congrArg _ a)))
    · choose q Φ s x w y using fun hd c m => (t hd c m).laid 0 b0
      choose s1 x1 w1 _ using fun hd c m => T.move T.co1 (x hd c m) b0
      refine ⟨fun hd c l j w => if m : c ∈ S.slots id then s1 hd c m l j (Function.curry (Function.invFun (emb id) w)) else b0,
        .inr ⟨ev, Γ, .inr ⟨κ1, ch, k, fun hd c m => ⟨q hd c m, _, _, x1 hd c m, (w1 hd c m).trans (w hd c m), fun l j Ω => by
          simp only [dif_pos m, iv _]; rfl⟩⟩⟩, fun slice z =>
        .inr (.inr (.inr ⟨T.lone κ1 ch ev Γ, ⟨rfl, e, fun _ => (Fin.is_lt _).trans_eq l.symm, ⟨a, b, l.le, c⟩, fun hd c m => .inl ?_⟩, k,
          ⟨T.pack1ok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩, u⟩))⟩
      have := census' (R' := R2 slice) (id := id) (hd := hd) (c := c) (wd := fun Ω => emb id fun z => Ω z.1 z.2) (N := T.M1 T.co1)
        T.A (x1 hd c m) {T.N1ok with} rfl (T.fixed1 _).1 (T.fixed1 _).2 (fun _ => rfl) h.same rfl
        (fun l j Ω => by simp only [R2, z, dif_pos m, iv _]; rfl) fun l _ Ω => y hd c m l fun j => (slice id hd c l j Ω).y
      exact fun l W q a e => (this l W q a e).imp_right fun f x => f (x.trans_eq ((List.length_map _).symm.trans (congrArg _ a)))
  choose sl u t using this
  exact ⟨sl, u, ⟨p.hB, h.fields.1, h.fields.2, p.hL⟩, fun id => t id sl rfl, h.inj, h.lk, {h.pi with}, h.heads, h.read, fun _ _ => h.wd, h.wb⟩
end Rig
section
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine WitnessLedger WitnessLedger.Real LoggedLedger.Frame ApprovalProof LoggedLedger.WideNodeRig.Rig
variable {B K' K1 ι E Gc Gs Cs Sp Tg Bs Ks Kt Yy J L Bk : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K]
  [Algebra B K'] [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1]
  [Algebra B K1] [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E]
  [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks]
  [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt] [Algebra Seal.F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] [Field L]
/-- sealed_spec for finders that read slices by the parse. -/
theorem drawn_named {T : Rig B K' C.K ι} {D : Std C} {R R0 : Kit (bytes C)} {hR : R0.h = hB T.sy T.P.p} {r0} {p : Plan E B C.K Gc Gs Cs Sp Tg rowP}
    {kind emb r π ap} (row : r ∈ srows) (h : T.Drawn K1 D hR r0 p (framed (sized R kind emb R.slice) D.w) kind emb r π ap)
    (hn : ∀ id, D.node id = false ↔ (kind id).isLeft) : ∃ slice, (∀ id, T.Parses K1 D hR r0 p R kind emb id (slice id)) ∧
      ∀ (V : Side L) (G) (X : Told (framed_is (sized R kind emb slice) D.w) V.par G)
      (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (N : ℝ) (n : ℕ), (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → X.Fd ≤ 8 * n →
    let Γ := (X.bare.reading Θ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q n N (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  (h.parsed (bytesB T.sy T.P.p D R0 hR)).imp fun s b => ⟨b.1, fun V _ X Θ _ _ => sealed_spec (sized R kind emb s) V hn X Θ row b.2⟩
end
namespace Full
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame ApprovalProof LoggedLedger.WideNodeRig.Rig
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
  (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow) (row : r ∈ srows) (K0 : 454 + 1 ≤ r.K) (V : Side K) (ek : Wd 32 ≃ (Fin 32 → E))
  (rd : Wd 48 ≃ (Fin 3 → K))
include row K0 V ek rd
/-- All premises of drawn_named, at any slices: an idle program, statements of fee 0, a seal with no type. -/
theorem named_met (δ δ' sl) : let R := T.kit r (T.gam r δ δ') sl
    T.Drawn (C := T.car) K1 T.std (R0 := T.R0 r) rfl T.r0 T.p (framed (sized (C := T.car) R R.kind R.emb R.slice) T.std.w) R.kind R.emb r T.wt (· = .app) ∧
    (∀ id, T.std.node id = false ↔ (R.kind id).isLeft) ∧ ∀ slice (n : ℕ), ∃ (V : Side K) (G : _)
      (X : Told (framed_is (sized (C := T.car) R R.kind R.emb slice) T.std.w) V.par G) (Θ : Closer K' K K ι (Fin 128) X.toReads G K),
      let Γ := (X.bare.reading Θ.seals Θ.call).game; (∀ b l, X.typed .grp b l) ∧ X.Fd ≤ 8 * n ∧
      (Γ.ledgerGame.use.Hyp X.Q n 1 (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) ∧ Γ.M.law.P Γ.ledgerGame.ShortCol ≤ 0 := by
  have k := (srows_sealed r row).holds
  intro R
  refine ⟨{T.drawn r δ δ' k K0 sl with}, fun id => (T.leaf r _ _ id).symm, fun slice n => ?_⟩
  let W := side T.Pk T.Fk {V with fill := T.std.fill, hm := T.hm} (hB T.sy T.P.p) ek rd
  obtain ⟨q, -⟩ := ok_exists W
  let Z := reads4 T.sy (sized (C := T.car) R R.kind R.emb slice) T.std.w W (fun _ => rfl)
    (fun _ => ⟨⟨⟨0, 0, 0, 0, (0, []), [], [], []⟩, 0, 0, ⟨zero 62, zero_len _⟩, 0, 0, []⟩, z64, []⟩) (fun _ => rfl) (fun _ c => c.elim 0 (·.1))
    (T.σ.pc (C := T.car)) .grp .app (·.2.1) rfl
    (fun _ _ w e => (Side.arows _ ek ek (fun _ => rfl) (fun _ => rd.apply_symm_apply _) _).2 ⟨w.2.1, w.2.2, e⟩)
    fun _ _ _ _ _ _ _ f => congrArg (parse T.σ.pcw) (f one_lt_two)
  obtain ⟨Θ, -⟩ := typed_types (Z := Z) (k := T.P.kp) (Ty := Empty) 0 0 (bat := nofun) (kind := nofun) (Fit := nofun) nofun T.cs.1 T.p.hL
    (Nat.card_eq_fintype_card.symm.trans T.cι)
  let d0 : Data (fm (sized (C := T.car) R R.kind R.emb slice) T.std.w) := (T.b0, T.b0, none, (([], 0, 0), [], []), 0, [])
  have ap : ∀ id b l, Z.typed id b l → ¬ Z.appr id := fun _ _ _ a b => nomatch a.symm.trans b
  let j : Job W.par := ⟨q, 0, 0, [], [], [], fun _ _ => W.par.k0, fun _ => W.par.k0, fun _ => rd.symm 0⟩
  let G := Θ.wide d0 (@Spec.std _ (inferInstanceAs (Fintype Ty)) (.plain _) Unit none) 0
  exact ⟨W, G, idle Z ap (T.r0, d0.2.2) j G, Θ.closer d0 _ 0, fun _ _ => rfl, (idle_ok Z ap (T.r0, d0.2.2) j G n
    (lt_of_lt_of_le (by have := k.wb.1; positivity) k.wb.2.2.2.2.2.2.1) (k.W0 _) fun c => by cases c <;> exact k.W0 _).imp_right (.imp_right And.left)⟩
end Full
end LoggedLedger.WideNodeRig
