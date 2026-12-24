import Join.NamedSlices
import Join.WideNamedSlices
/-! One kit with nodes of both sizes; nodes of j = 35 also take the four and the one of j = 31. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger.WideNodeRig.Rig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof WitnessLedger WitnessLedger.Real
variable {B K' K1 ι E Gc Gs Cs Sp Tg : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Field E] [Algebra E B] [Algebra E C.K] [CharP B 2] [Fintype E] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] (T : Rig B K' C.K ι) (x : Fin (4 * 31 + 3) ↪ C.K)
/-- The same rig at j = 31. -/
noncomputable abbrev low : NarrowNodeRig.Rig B K' C.K ι :=
  ⟨T.toTow, T.ρ, T.sy, T.xg, T.xg_deg, T.xg_seen, T.τ, T.τ_out, T.βK, T.x1, x, T.z, T.pt, T.lo, T.lo1, T.A, T.d4, T.d1⟩
def up : Cell 31 ↪ Cell 35 := (Function.Embedding.refl _).prodMap (Fin.castAddEmb 4)
variable {D : Std C} {R0 : Kit (bytes C)} (hR : R0.h = hB T.sy T.P.p) (r0 : (bytes C).Rec) (p : Plan E B C.K Gc Gs Cs Sp Tg rowP)
section
variable {T x hR}
unseal NarrowNodeRig.Rig.g WideNodeRig.Rig.g in
theorem four31 {ch sl ev ls id} (h : (T.low x).IsFour ch sl ev ls D R0 id) (δ δ' c) (b0 : (bytes C).Body) : ∃ sl, ∃ s : Tabled (bytesB T.sy T.P.p D R0 hR) [id]
    (fun _ _ => True) (T.grid T.p1 c) T.κ.linearIndependent ((((((h.kin r0).wires (h.neat r0)).tab (h.tests r0)).cells ((h.cells r0).trans up)).keep δ δ').Γ
      (T.grid T.p1 c) T.κ.linearIndependent) sl, s.lay = (h.kin r0).lay ∧ s.has.Exact := by
  refine (Kin.tabled (N := T.NN T.p1) (T.grid T.p1 c) T.κ.linearIndependent {h.kin r0 with} (h.neat r0) (h.tests r0) (fun l d =>
    (HLin.tests_iff _ _ _ _ (ub := ub2) ?_ ?_ ?_ l d).trans ?_) δ δ' b0 _).imp fun _ => .imp fun _ e => ⟨congrArg Kin.lay e.1, e.2⟩
  · rintro e (φ | φ | φ)
    exacts [φ.elim, φ.elim, (if_congr (NarrowNodeRig.sc4_63 e) rfl rfl).trans (by
      rcases e with _ | _ | _ | _; exacts [if_neg nofun, if_neg nofun, if_neg nofun, if_pos rfl])]
  · exact fun e _ n => ⟨.inr (.inr true), by_contra fun x => n (if_neg (Ne.symm x))⟩
  · rintro _ _ (w | w | w) _ _ _ _ x
    exacts [w.elim, w.elim, congrArg _ (funext fun n => x n rfl)]
  · exact ⟨fun a => ⟨fun | ⟨0, _⟩ => a, nofun⟩, fun a => a.1 0⟩
unseal NarrowNodeRig.Rig.g WideNodeRig.Rig.g in
theorem one31 {κ1 : Fin 4 → K1} {ch ev c0 id} (h : (T.low x).IsOne κ1 ch ev c0 D R0 id) (δ δ' c) (b0 : (bytes C).Body) : ∃ sl, ∃ s : Tabled (bytesB T.sy T.P.p D R0 hR) [id]
    (fun _ _ => True) (T.grid T.p1 c) T.κ.linearIndependent ((((((h.kin r0).wires (h.neat r0)).tab (h.tests r0)).cells ((h.cells r0).trans up)).keep δ δ').Γ
      (T.grid T.p1 c) T.κ.linearIndependent) sl, s.lay = (h.kin r0).lay ∧ s.has.Exact := by
  refine (Kin.tabled (N := T.NN T.p1) (T.grid T.p1 c) T.κ.linearIndependent {h.kin r0 with} (h.neat r0) (h.tests r0) (fun l d =>
    (HLin.tests_iff _ _ _ _ (ub := ub2) ?_ ?_ ?_ l d).trans ?_) δ δ' b0 _).imp fun _ => .imp fun _ e => ⟨congrArg Kin.lay e.1, e.2⟩
  · rintro e (φ | φ | φ)
    exacts [φ.elim, φ.elim, (if_congr (NarrowNodeRig.sc1.injective.eq_iff (b := .inr (.inr true))) rfl rfl).trans (by
      rcases e with _ | _ | _ | _; exacts [if_neg nofun, if_neg nofun, if_neg nofun, if_pos rfl])]
  · exact fun e _ n => ⟨.inr (.inr true), by_contra fun x => n (if_neg (Ne.symm x))⟩
  · rintro _ _ (w | w | w) _ _ _ _ x
    exacts [w.elim, w.elim, congrArg _ (funext fun n => x n rfl)]
  · exact ⟨fun a => ⟨fun | ⟨0, _⟩ => a, nofun⟩, fun a => a.1 0⟩
end
variable (K1 D) in
/-- The seven lists of a node of j = 35, with their layouts; children of j = 31 keep their cells. -/
inductive Mix : ∀ ts : List C.Ty, (List (bytes C).Rec → T.N0.Gam) → (∀ j : Fin ts.length, Lay (bytesB T.sy T.P.p D R0 hR) ts[j]) → Prop
  | own {ts} (k : T.Kind K1 D hR r0 p ts) (δ δ') : Mix ts ((k.tab.keep δ δ').Γ (S := T.NN T.p1) (T.grid T.p1 0) T.κ.linearIndependent) k.lay
  | four {ch sl ev ls id} (h : (T.low x).IsFour ch sl ev ls D R0 id) (δ δ') :
      Mix [id] ((((((h.kin r0).wires (h.neat r0)).tab (h.tests r0)).cells ((h.cells r0).trans up)).keep δ δ').Γ (S := T.NN T.p1) (T.grid T.p1 0) T.κ.linearIndependent) (h.kin r0).lay
  | one {κ1 : Fin 4 → K1} {ch ev c0 id} (h : (T.low x).IsOne κ1 ch ev c0 D R0 id) (δ δ') :
      Mix [id] ((((((h.kin r0).wires (h.neat r0)).tab (h.tests r0)).cells ((h.cells r0).trans up)).keep δ δ').Γ (S := T.NN T.p1) (T.grid T.p1 0) T.κ.linearIndependent) (h.kin r0).lay
variable (D) in
/-- u spells bodies in the layouts lay from blocks parsed off the word, at the cells of a table on L with weights Γ. -/
def Off {J I A1 A2 T2 Eq σ Q Ca H Rr Ep : Type} [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype Eq] [Fintype Ca] [Fintype H]
    [Fintype Rr] [Fintype Ep] {N : NodeRounds.Sys F2 B C.K J I A1 A2 T2 Eq σ Q} {hw : H → Fin 68 → C.K} {h : TapeTheorems.NodeRounds.Holds N T.P.p hw Rr Ep} {c : Fin N.cb}
    (L : Grid Ca (Fin 2) ((Ca × Fam) ⊕ Sc) h c (Fin 128)) {ts : List C.Ty} (Γ : List (bytes C).Rec → N.Gam)
    (lay : ∀ j : Fin ts.length, Lay (bytesB T.sy T.P.p D R0 hR) ts[j]) (u : List (bytes C).Rec → ℕ → (A1 → T2 → C.K) → (bytes C).Body) : Prop :=
  ∃ (Φ : _) (s : Tabled (bytesB T.sy T.P.p D R0 hR) ts Φ L T.κ.linearIndependent Γ u), s.lay = lay ∧
    ∀ l (y : ℕ → _), (Φ l fun j => y j) → 1 < ts.length → (y 0).2.1 = (y 1).2.1
variable {T x hR r0 p}
theorem Mix.laid {ts Γ lay} (m : T.Mix K1 x D hR r0 p ts Γ lay) (c) (b0 : (bytes C).Body) : ∃ u, Off T D hR (T.grid T.p1 c) Γ lay u := by
  have e : ∀ t : Tab B C.K (Fin 1640) (Fin 243) (List (bytes C).Rec) (Cell 35) Sc,
    t.Γ (S := T.NN T.p1) (T.grid T.p1 0) T.κ.linearIndependent = t.Γ (S := T.NN T.p1) (T.grid T.p1 c) T.κ.linearIndependent := fun _ => rfl
  rcases m with ⟨k, δ, δ'⟩ | ⟨h, δ, δ'⟩ | ⟨h, δ, δ'⟩
  · obtain ⟨Φ, u, s⟩ := k.laid δ δ' c b0
    exact ⟨u, Φ, s⟩
  · obtain ⟨u, s, y, -⟩ := four31 (hR := hR) r0 h δ δ' c b0
    rw [e]; exact ⟨u, _, s, y, fun _ _ _ x => absurd x (lt_irrefl 1)⟩
  · obtain ⟨u, s, y, -⟩ := one31 (hR := hR) r0 h δ δ' c b0
    rw [e]; exact ⟨u, _, s, y, fun _ _ _ x => absurd x (lt_irrefl 1)⟩
variable (T x K1 D hR r0 p) in
/-- A node type of either size; with pin, u is the parse. -/
inductive Knot (S : Kit (bytes C)) (pin : Prop) (id : C.Ty) : ∀ k2, Lf (bytes C) ⊕ Nd (bytes C) 63 k2 → ((Fin (63 + 1) × Fin (k2 + 1) → C.K) → C.Word) →
    (C.Hd → C.Sl → List (bytes C).Rec → ℕ → C.Word → (bytes C).Body) → Prop
  | f31 {u} (em) (ev Γ ch sl) (e : ∀ cl c, S.ev cl c = ev cl) (a : S.ε id = four.ε ∧ S.b id = four.b ∧ #(S.slots id) ≤ 4)
      (w : NarrowNodeRig.Coins4 ((T.low x).node ch sl ev Γ) (S.law id)) (t : ∀ hd, ∀ c ∈ S.slots id, ∃ (k : (T.low x).Kind K1 D hR r0 p (S.types id hd c)) (δ δ' : _), Γ hd c = (k.tab.keep δ δ').Γ (S := (T.low x).NN (T.low x).p1) ((T.low x).grid (T.low x).p1 0) T.κ.linearIndependent ∧
      (pin → Off T D hR ((T.low x).grid (T.low x).p1 (sl c)) (Γ hd c) k.lay fun l j Ω => u hd c l j (em fun z => Ω z.1 z.2))) :
      Knot S pin id 402 (.inr (((T.low x).node ch sl ev Γ).nd (S.law id) (S.ε id))) em u
  | o31 {u} (em) (ev Γ) (κ1 : Fin 4 → K1) (ch) (e : ∀ cl c, S.ev cl c = ev cl) (a : S.ε id = one.ε ∧ S.b id = one.b ∧ #(S.slots id) ≤ 1)
      (w : NarrowNodeRig.Coins1 ((T.low x).lone κ1 ch ev Γ) (S.law id)) (t : ∀ hd, ∀ c ∈ S.slots id, ∃ (k : (T.low x).Kind K1 D hR r0 p (S.types id hd c)) (δ δ' : _), Γ hd c = (k.tab.keep δ δ').Γ (S := (T.low x).NN (T.low x).p1) ((T.low x).grid (T.low x).p1 0) T.κ.linearIndependent ∧
      (pin → Off T D hR ((T.low x).grid1 (T.low x).co1) (Γ hd c) k.lay fun l j Ω => u hd c l j (em fun z => Ω z.1 z.2))) :
      Knot S pin id 402 (.inr (((T.low x).lone κ1 ch ev Γ).nd (S.law id) (S.ε id))) em u
  | f35 {u} (em) (ev Γ ch sl) (e : ∀ cl c, S.ev cl c = ev cl) (a : S.ε id = four.ε ∧ S.b id = four.b ∧ #(S.slots id) ≤ 4)
      (w : NarrowNodeRig.Coins4 (T.node ch sl ev Γ) (S.law id)) (t : ∀ hd, ∀ c ∈ S.slots id, ∃ lay, T.Mix K1 x D hR r0 p (S.types id hd c) (Γ hd c) lay ∧ (pin → Off T D hR (T.grid T.p1 (sl c)) (Γ hd c) lay fun l j Ω => u hd c l j (em fun z => Ω z.1 z.2))) :
      Knot S pin id 454 (.inr ((T.node ch sl ev Γ).nd (S.law id) (S.ε id))) em u
  | o35 {u} (em) (ev Γ) (κ1 : Fin 4 → K1) (ch) (e : ∀ cl c, S.ev cl c = ev cl) (a : S.ε id = one.ε ∧ S.b id = one.b ∧ #(S.slots id) ≤ 1)
      (w : NarrowNodeRig.Coins1 (T.lone κ1 ch ev Γ) (S.law id)) (t : ∀ hd, ∀ c ∈ S.slots id, ∃ lay, T.Mix K1 x D hR r0 p (S.types id hd c) (Γ hd c) lay ∧ (pin → Off T D hR (T.grid1 T.co1) (Γ hd c) lay fun l j Ω => u hd c l j (em fun z => Ω z.1 z.2))) :
      Knot S pin id 454 (.inr ((T.lone κ1 ch ev Γ).nd (S.law id) (S.ε id))) em u
variable {S : Kit (bytes C)}
theorem Knot.pinned {id k2 kd em u} (n : Knot K1 T x D hR r0 p S False id k2 kd em u) (i : Function.Injective em) (b0 : (bytes C).Body) :
    ∃ u, Knot K1 T x D hR r0 p S True id k2 kd em u := by
  have iv := Function.leftInverse_invFun i
  rcases n with ⟨em, ev, Γ, ch, sl, e, a, w, t⟩ | ⟨em, ev, Γ, κ1, ch, e, a, w, t⟩ | ⟨em, ev, Γ, ch, sl, e, a, w, t⟩ | ⟨em, ev, Γ, κ1, ch, e, a, w, t⟩
  · choose k δ δ' g _ using t
    have : ∀ hd c m, ∃ s, Off T D hR ((T.low x).grid (T.low x).p1 (sl c)) (Γ hd c) (k hd c m).lay s := fun hd c m => by
      obtain ⟨Φ, u, s⟩ := (k hd c m).laid (δ hd c m) (δ' hd c m) (sl c) b0
      rw [g hd c m]; exact ⟨u, Φ, s⟩
    choose s y using this
    exact ⟨fun hd c l j w => if m : c ∈ S.slots id then s hd c m l j (Function.curry (Function.invFun em w)) else b0, .f31 em ev Γ ch sl e a w fun hd c m => ⟨_, _, _, g hd c m, fun _ => by simp only [dif_pos m, iv _]; exact y hd c m⟩⟩
  · choose k δ δ' g _ using t
    have : ∀ hd c m, ∃ s, Off T D hR ((T.low x).grid1 (T.low x).co1) (Γ hd c) (k hd c m).lay s := fun hd c m => by
      obtain ⟨Φ, u, s, y, z⟩ := (k hd c m).laid (δ hd c m) (δ' hd c m) 0 b0
      obtain ⟨u', s', y', -⟩ := (T.low x).move (T.low x).co1 s b0
      rw [g hd c m]; exact ⟨u', Φ, s', y'.trans y, z⟩
    choose s y using this
    exact ⟨fun hd c l j w => if m : c ∈ S.slots id then s hd c m l j (Function.curry (Function.invFun em w)) else b0, .o31 em ev Γ κ1 ch e a w fun hd c m => ⟨_, _, _, g hd c m, fun _ => by simp only [dif_pos m, iv _]; exact y hd c m⟩⟩
  · choose k g _ using t
    choose s y using fun hd c m => (g hd c m).laid (sl c) b0
    exact ⟨fun hd c l j w => if m : c ∈ S.slots id then s hd c m l j (Function.curry (Function.invFun em w)) else b0, .f35 em ev Γ ch sl e a w fun hd c m => ⟨_, g hd c m, fun _ => by simp only [dif_pos m, iv _]; exact y hd c m⟩⟩
  · choose k g _ using t
    have : ∀ hd c m, ∃ s, Off T D hR (T.grid1 T.co1) (Γ hd c) (k hd c m) s := fun hd c m => by
      obtain ⟨u, Φ, s, y, z⟩ := (g hd c m).laid 0 b0
      obtain ⟨u', s', y', -⟩ := T.move T.co1 s b0
      exact ⟨u', Φ, s', y'.trans y, z⟩
    choose s y using this
    exact ⟨fun hd c l j w => if m : c ∈ S.slots id then s hd c m l j (Function.curry (Function.invFun em w)) else b0, .o35 em ev Γ κ1 ch e a w fun hd c m => ⟨_, g hd c m, fun _ => by simp only [dif_pos m, iv _]; exact y hd c m⟩⟩
def Part {K4 : Type} [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] (S R : Kit (bytes C)) (id : C.Ty) {k2 : ℕ}
    (em : (Fin (63 + 1) × Fin (k2 + 1) → C.K) → C.Word) (N : Eight (bytes C) F2 B K4 63 k2) (s : Shape) (sl : C.Sl → Fin N.N0.cb) : Prop :=
  N.N0.tr = Algebra.trace F2 B ∧ (∀ cl c, S.ev cl c = N.ev cl) ∧ (∀ z, N.ix z < S.ℓ id) ∧ (S.ε id = s.ε ∧ S.b id = s.b ∧ S.ℓ id ≤ 65536 ∧ #(S.slots id) ≤ s.cb) ∧
    ∀ hd, ∀ c ∈ S.slots id, ∀ l W y, l.map (·.id) = R.types id hd c → (N.N hd).Eqs W (sl c) (N.Γ hd c l) 0 →
      R.sys.Valid id hd c l y (em fun z => (N.N hd).word W (sl c) z.1 z.2)
theorem Knot.parts {id k2 kd em} {R : Kit (bytes C)} (n : Knot K1 T x D hR r0 p S True id k2 kd em (R.slice id)) (l : S.ℓ id = 65536)
    (ck : ∀ r b, (framed R0 D.w).sys.Check r b → R.sys.Check r b) (ty : ∀ hd c, R.types id hd c = S.types id hd c)
    (hφ : ∀ hd c l y Ω, (1 < (S.types id hd c).length → (R.slice id hd c l 0 Ω).y.2.1 = (R.slice id hd c l 1 Ω).y.2.1) → R.φ id hd c l y Ω) :
    (∃ N : Eight (bytes C) F2 B K' 63 k2, Part S R id em N four N.sl ∧ kd = .inr (N.nd (S.law id) (S.ε id)) ∧ N.Sizes 2 696 32 4 ∧
      Function.Injective N.z ∧ (∀ c b, b ∉ Set.range N.pi → N.N0.pk c b = 0) ∧ NarrowNodeRig.Coins4 N (S.law id)) ∨
    ∃ N : One (bytes C) B K1 63 k2, Part S R id em N.toEight one (fun _ => N.c0) ∧ kd = .inr (N.nd (S.law id) (S.ε id)) ∧ N.Sizes 1 194 23 1 ∧
      NarrowNodeRig.Coins1 N (S.law id) := by
  rcases n with ⟨em, ev, Γ, ch, sl, e, a, w, t⟩ | ⟨em, ev, Γ, κ1, ch, e, a, w, t⟩ | ⟨em, ev, Γ, ch, sl, e, a, w, t⟩ | ⟨em, ev, Γ, κ1, ch, e, a, w, t⟩
  · refine .inl ⟨(T.low x).node ch sl ev Γ, ⟨rfl, e, fun _ => (Fin.is_lt _).trans_eq l.symm, ⟨a.1, a.2.1, l.le, a.2.2⟩, fun hd c m => ?_⟩, rfl,
      ⟨(T.low x).packok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩, T.z.injective, (T.low x).pk0, w⟩
    obtain ⟨_, _, _, -, q⟩ := t hd c m
    obtain ⟨_, s, -, y⟩ := q trivial
    exact census' (R := framed R0 D.w) (R' := R) (id := id) (hd := hd) (c := c) (wd := fun Ω => em fun z => Ω z.1 z.2) (N := (T.low x).NN (T.low x).p1) T.A s ((T.low x).NNok _) rfl ((T.low x).fixed _ _).1 ((T.low x).fixed _ _).2 (fun _ => rfl) ck
      (ty hd c) (fun _ _ _ => rfl) fun l _ Ω f => hφ _ _ _ _ _ (y l (fun j => (R.slice id hd c l j Ω).y) f)
  · refine .inr ⟨(T.low x).lone κ1 ch ev Γ, ⟨rfl, e, fun _ => (Fin.is_lt _).trans_eq l.symm, ⟨a.1, a.2.1, l.le, a.2.2⟩, fun hd c m => ?_⟩, rfl,
      ⟨(T.low x).pack1ok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩, w⟩
    obtain ⟨_, _, _, -, q⟩ := t hd c m
    obtain ⟨_, s, -, y⟩ := q trivial
    exact census' (R := framed R0 D.w) (R' := R) (id := id) (hd := hd) (c := c) (wd := fun Ω => em fun z => Ω z.1 z.2) (N := (T.low x).M1 (T.low x).co1) T.A s {(T.low x).N1ok with} rfl ((T.low x).fixed1 _).1 ((T.low x).fixed1 _).2 (fun _ => rfl) ck
      (ty hd c) (fun _ _ _ => rfl) fun l _ Ω f => hφ _ _ _ _ _ (y l (fun j => (R.slice id hd c l j Ω).y) f)
  · refine .inl ⟨T.node ch sl ev Γ, ⟨rfl, e, fun _ => (Fin.is_lt _).trans_eq l.symm, ⟨a.1, a.2.1, l.le, a.2.2⟩, fun hd c m => ?_⟩, rfl,
      ⟨T.packok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩, T.z.injective, T.pk0, w⟩
    obtain ⟨_, -, q⟩ := t hd c m
    obtain ⟨_, s, -, y⟩ := q trivial
    exact census' (R := framed R0 D.w) (R' := R) (id := id) (hd := hd) (c := c) (wd := fun Ω => em fun z => Ω z.1 z.2) (N := T.NN T.p1) T.A s (T.NNok _) rfl (T.fixed _ _).1 (T.fixed _ _).2 (fun _ => rfl) ck
      (ty hd c) (fun _ _ _ => rfl) fun l _ Ω f => hφ _ _ _ _ _ (y l (fun j => (R.slice id hd c l j Ω).y) f)
  · refine .inr ⟨T.lone κ1 ch ev Γ, ⟨rfl, e, fun _ => (Fin.is_lt _).trans_eq l.symm, ⟨a.1, a.2.1, l.le, a.2.2⟩, fun hd c m => ?_⟩, rfl,
      ⟨T.pack1ok, ⟨rfl, rfl, rfl, rfl⟩, ⟨le_rfl, (by decide : 243 + 1 ≤ 245), le_rfl, le_rfl, by simp, by simp, by simp, T.th⟩, le_rfl⟩, w⟩
    obtain ⟨_, -, q⟩ := t hd c m
    obtain ⟨_, s, -, y⟩ := q trivial
    exact census' (R := framed R0 D.w) (R' := R) (id := id) (hd := hd) (c := c) (wd := fun Ω => em fun z => Ω z.1 z.2) (N := T.M1 T.co1) T.A s {T.N1ok with} rfl (T.fixed1 _).1 (T.fixed1 _).2 (fun _ => rfl) ck
      (ty hd c) (fun _ _ _ => rfl) fun l _ Ω f => hφ _ _ _ _ _ (y l (fun j => (R.slice id hd c l j Ω).y) f)
variable (S) (k2 : C.Ty → ℕ) (kind : ∀ id, Lf (bytes C) ⊕ Nd (bytes C) 63 (k2 id)) (emb : ∀ id, (Fin (63 + 1) × Fin (k2 id + 1) → C.K) → C.Word)
noncomputable abbrev sizes (slice : C.Ty → C.Hd → C.Sl → List (bytes C).Rec → ℕ → C.Word → (bytes C).Body) : Kit (bytes C) :=
  {S with rd := fun id => ⟨63, k2 id, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, kind := kind, emb := emb, slice := slice
          φ := fun id hd c l _ Ω => 1 < l.length → (slice id hd c l 0 Ω).y.2.1 = (slice id hd c l 1 Ω).y.2.1}
variable (T x K1 D hR r0 p) (r : NRow) (π : C.Ty → C.Hd → C.Sl → ℝ) (ap : C.Ty → Prop)
/-- Drawn, with nodes of both sizes. -/
structure Both : Prop where
  fields : Fintype.card K' = 2 ^ 32 ∧ Fintype.card K1 = 2 ^ 64
  same : ∀ y b, (framed R0 D.w).sys.Check y b → (sizes S k2 kind emb S.slice).sys.Check y b
  types : ∀ id, let R := sizes S k2 kind emb S.slice
    (¬ ap id ∧ ∃ (Z : Tip (bytes C) F2 B) (ρ : _), R.Pay r id Z ρ) ∨ (ap id ∧ ∃ A : Signer (bytes C) B, R.Appr id A) ∨
    S.ℓ id = 65536 ∧ Knot K1 T x D hR r0 p S False id (k2 id) (kind id) (emb id) (S.slice id)
  inj : (∀ id, Function.Injective (S.encLeaf id)) ∧ (∀ id k, Function.Injective (S.encNode id k)) ∧
    Function.Injective S.en ∧ ∀ id, Function.Injective (emb id)
  lk : 2 ^ 256 ≤ Fintype.card C.Link
  pi : (sizes S k2 kind emb S.slice).Pi π r.a (32 / 33) (2 ^ 14)
  heads : let R := sizes S k2 kind emb S.slice; ∀ id hd, ¬ R.leaf id → R.allowed id hd → ∑ s ∈ R.slots id, π id hd s ≤ 2 ^ 14 ∧ ∀ s ∈ R.slots id,
    (8 ≤ π id hd s ∧ ∃ j, R.leaf j ∧ ¬ ap j ∧ (R.types id hd s = [j] ∨ ∃ j', R.types id hd s = [j, j'] ∧ R.leaf j' ∧ ap j')) ∨
    (R.types id hd s = [] ∧ π id hd s = 0) ∨ ∃ j, R.types id hd s = [j] ∧ ¬ R.leaf j ∧ 9 ≤ π id hd s
  read : let R := sizes S k2 kind emb S.slice; ∀ id hd s, (if ∃ j ∈ R.types id hd s, R.leaf j then r.dL else r.dN).Fits R id hd s ∧
    Function.Injective (R.rl id hd s).z1 ∧ Function.Injective (R.rl id hd s).z2 ∧ Function.Injective (R.rl id hd s).z3
  wd : ∀ id, k2 id + 1 ≤ r.K
  wb : S.wb = r.wb ∧ r.W 64 ≤ S.W ∧ 0 < S.W'
variable {T x K1 D hR r0 p S k2 kind emb r π ap}
variable (T x K1 D hR r0 p S k2 kind emb) in
/-- At every node type, the slices are the parse of the word. -/
def Parsed (slice : C.Ty → C.Hd → C.Sl → List (bytes C).Rec → ℕ → C.Word → (bytes C).Body) : Prop :=
  ∀ id, (kind id).isLeft ∨ Knot K1 T x D hR r0 p S True id (k2 id) (kind id) (emb id) (slice id)
theorem Knot.node {pin id k2 kd em u} (n : Knot K1 T x D hR r0 p S pin id k2 kd em u) : ¬ kd.isLeft := by cases n <;> nofun
/-- Built, for any slices that are the parse. -/
theorem Both.built_of (h : Both K1 T x D hR r0 p S k2 kind emb r π ap) {R1 : Kit (bytes C)} {Z : Sponge B C.K (Fin 4)} (Y : Bytes R1.sys Z) {slice}
    (u : Parsed K1 T x D hR r0 p S k2 kind emb slice) : (sizes S k2 kind emb slice).Built K' K1 Y r π ap := by
  refine ⟨⟨p.hB, h.fields.1, h.fields.2, p.hL⟩, fun id => ?_, h.inj, h.lk, {h.pi with}, h.heads, h.read, fun id _ => h.wd id, h.wb⟩
  rcases h.types id with ⟨n, Z, ρ, a⟩ | ⟨n, A, a⟩ | ⟨l, n⟩
  · exact .inl ⟨n, Z, ρ, {a with}⟩
  · exact .inr (.inl ⟨n, A, {a with}⟩)
  refine .inr (.inr ((Knot.parts (R := {sizes S k2 kind emb slice with
      φ := fun id hd c l _ Ω => 1 < (S.types id hd c).length → (slice id hd c l 0 Ω).y.2.1 = (slice id hd c l 1 Ω).y.2.1})
      ((u id).resolve_left n.node) l h.same (fun _ _ => rfl) fun _ _ _ _ _ f => f).imp
      (.imp fun N a => ⟨⟨a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1, fun hd c m => .inl fun l W q i e => ?_⟩, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩)
      (.imp fun N a => ⟨⟨a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1, fun hd c m => .inl fun l W q i e => ?_⟩, a.2.1, a.2.2.1, a.2.2.2⟩)))
  all_goals exact (a.1.2.2.2.2 hd c m l W q i e).imp_right fun f y => f (y.trans_eq ((List.length_map _).symm.trans (congrArg _ i)))
/-- Such slices exist. -/
theorem Both.parsed (h : Both K1 T x D hR r0 p S k2 kind emb r π ap) : ∃ slice : ∀ _, _, ∀ id, slice id = S.slice id ∧ (kind id).isLeft ∨
    Knot K1 T x D hR r0 p S True id (k2 id) (kind id) (emb id) (slice id) := by
  have b0 : (bytes C).Body := ⟨default, default, default, default, fun _ => ⟨zero 32, zero_len _⟩, default⟩
  refine (skolem (p := fun id u => u = S.slice id ∧ (kind id).isLeft ∨ Knot K1 T x D hR r0 p S True id (k2 id) (kind id) (emb id) u)).1 fun id => ?_
  rcases h.types id with ⟨-, Z, ρ, a⟩ | ⟨-, A, a⟩ | ⟨-, n⟩
  exacts [⟨_, .inl ⟨rfl, congrArg Sum.isLeft a.kind⟩⟩, ⟨_, .inl ⟨rfl, congrArg Sum.isLeft a.kind⟩⟩, (n.pinned (h.inj.2.2.2 id) b0).imp fun _ => .inr]
/-- Built, with named slices; it feeds sealed_spec, spec_mean, raid_bytes and the branch tops. -/
theorem Both.built (h : Both K1 T x D hR r0 p S k2 kind emb r π ap) {R1 : Kit (bytes C)} {Z : Sponge B C.K (Fin 4)} (Y : Bytes R1.sys Z) :
    ∃ slice, (∀ id, slice id = S.slice id ∧ (kind id).isLeft ∨ Knot K1 T x D hR r0 p S True id (k2 id) (kind id) (emb id) (slice id)) ∧
      (sizes S k2 kind emb slice).Built K' K1 Y r π ap :=
  h.parsed.imp fun _ u => ⟨u, h.built_of Y fun id => (u id).imp_left And.right⟩
theorem both_low {kind emb} (h : (T.low x).Drawn K1 D hR r0 p S kind emb r π ap) : Both K1 T x D hR r0 p S (fun _ => 402) kind emb r π ap :=
  ⟨h.fields, h.same, fun id => (h.types id).imp_right (.imp_right fun ⟨l, ev, Γ, e, t, n⟩ => ⟨l, by
    rcases n with ⟨ch, sl, k, a, b, c, u⟩ | ⟨κ1, ch, k, a, b, c, u⟩ <;> rw [k]
    exacts [.f31 _ ev Γ ch sl e ⟨a, b, c⟩ u fun hd c m => let ⟨k, δ, δ', g⟩ := t hd c m; ⟨k, δ, δ', g, False.elim⟩,
      .o31 _ ev Γ κ1 ch e ⟨a, b, c⟩ u fun hd c m => let ⟨k, δ, δ', g⟩ := t hd c m; ⟨k, δ, δ', g, False.elim⟩]⟩),
    h.inj, h.lk, h.pi, h.heads, h.read, fun _ => h.wd, h.wb⟩
variable {Bs Ks Kt Yy J L Bk : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field Kt] [Fintype Kt]
  [Algebra Seal.F2 Kt] [CharP Kt 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] [Field L]
/-- sealed_spec for nodes of both sizes and any slices that are the parse. -/
theorem both_parsed (row : r ∈ srows) (h : Both K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb r π ap)
    (hn : ∀ id, D.node id = false ↔ (kind id).isLeft) {slice} (u : Parsed K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb slice)
    (V : Side L) (G) (X : Told (framed_is (sizes S k2 kind emb slice) D.w) V.par G)
    (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (N : ℝ) (n : ℕ) : (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → X.Fd ≤ 8 * n →
    let Γ := (X.bare.reading Θ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q n N (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  sealed_spec (sizes S k2 kind emb slice) V hn X Θ row (h.built_of (bytesB T.sy T.P.p D R0 hR) u)
/-- sealed_spec for nodes of both sizes, slices named. -/
theorem both_spec (row : r ∈ srows) (h : Both K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) k2 kind emb r π ap)
    (hn : ∀ id, D.node id = false ↔ (kind id).isLeft) : ∃ slice, (∀ id, slice id = S.slice id ∧ (kind id).isLeft ∨
      Knot K1 T x D hR r0 p (framed (sizes S k2 kind emb S.slice) D.w) True id (k2 id) (kind id) (emb id) (slice id)) ∧
      ∀ (V : Side L) (G) (X : Told (framed_is (sizes S k2 kind emb slice) D.w) V.par G)
      (Θ : Closer Bs Ks Kt Yy J X.toReads G Bk) (N : ℝ) (n : ℕ), (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → X.Fd ≤ 8 * n →
    let Γ := (X.bare.reading Θ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q n N (r.W r.cm) fun k : Bool => bif k then r.W 64 else r.W r.dg) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ r.level :=
  (h.built (bytesB T.sy T.P.p D R0 hR)).imp fun s b => ⟨b.1, fun V _ X Θ _ _ => sealed_spec (sizes S k2 kind emb s) V hn X Θ row b.2⟩
end LoggedLedger.WideNodeRig.Rig
