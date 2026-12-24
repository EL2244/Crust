import Join.CellReaders
/-! Lemma S4.2 for the programs of heads, full items and tops; these programs close every small list of items in format that pass their tests. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par WitnessLedger.Real Frame
  ApprovalProof ApprovalProof.Plan
section
variable {B K Gk Gm Bd Yy : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] [Fintype Gm]
  [Fintype K] [Fintype Gk] [Fintype Yy] [DecidableEq Yy] {p : St B K (Fin 68) (Fin 4) → St B K (Fin 68) (Fin 4)}
theorem HL.prog {Rc Dt : Type} [Inhabited Rc] {q : Gm → MvPolynomial Gk K} (d : ∀ j, (q j).totalDegree ≤ 4) {sg : _ ≃+ St B K (Fin 68) (Fin 4)} {k : Seal.Kp Yy}
    (hp : ∀ v, p (sg v) = sg (k.perm 3 v)) {Dom} {Good : Rc → Bd → Prop} (c : HL (fun j v => MvPolynomial.eval v (q j)) (blocks p) Dom Good)
    (out : Rc → Bd → Dt) (bat : Bool) : let l := Net.prog d hp (c.netTest out) bat
    l.g.s = Nat.card c.Ca ∧ l.g.nr = l.g.s * 72 + Nat.card c.t.Cn ∧
      ∀ ρ u, Dom ρ → Good ρ (c.body ρ u) → ∃ v, l.Meets ρ v ∧ l.dec ρ v = out ρ (c.body ρ u) := by
  obtain ⟨-, -, b, n⟩ := Net.prog_sizes d hp (c.netTest out) bat
  refine ⟨b, n.trans ?_, fun ρ u x y => let ⟨_, _, r, e⟩ := c.net_runs out x y; e ▸ Net.prog_meets d hp _ bat r⟩
  show Nat.card c.Ca * 4 + Nat.card (c.Ca × Fin 68 ⊕ c.t.Cn) = _
  simp only [b, Nat.card_sum, Nat.card_prod, Nat.card_fin]
  show _ = Nat.card c.Ca * 72 + _
  ring
namespace Frame
variable {L : Type} [Field L] {C : Car} {sy : Byte × Byte ≃ B} {D : Std C} {R : Kit (bytes C)} {V : Side L}
  {Z : Reads ((fm R D.w).heads (framed_is R D.w)) V.par} {a : Base Yy p sy Z}
  {J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E]
  {M : NodeRounds.Sys F2 B K J I A1 A2 T2 E σ Q} (deg : ∀ j, (M.gate j).totalDegree ≤ 4) {κ : Fin 8 → K} (hκ : LinearIndependent B κ) (bat : Bool)
/-- **All types**: one site a call, depth 3 thin and 4 stacked, and the rows vanish exactly when the calls chain and the type's test holds. -/
theorem Cut.prog_shape (i : Cut a M) : let l := i.prog deg hκ bat
    l.g.bat = bat ∧ l.g.C = Nat.card i.net.Ca ∧ (∀ o ρ w, (l.g.circ o ρ).dep w ≤ 3 + bat.toNat) ∧
    ∀ ρ v, l.Meets ρ v ↔ let st := fun x => a.sg (v (l.cell x)); i.net.Runs p ρ (i.net.block p st) st :=
  ⟨rfl, Nat.card_eq_fintype_card.symm, netProg_depth _ _ _ bat, Net.prog_rows deg a.hp _ bat⟩
/-- **Heads**: the blocks of the first digest, a call a step, six names; no product. Inputs that meet the rows spell a head that passes Open and Tie.
The head of a body in format that passes has such inputs, and they spell it. -/
theorem heads_named {id} (N : LeafFmt sy D R id) (hN : N.nO = a.nO) (r0) : let l := (Cut.head (M := M) N hN r0).prog deg hκ bat
    l.g.s = (D.fl (64 + N.nO) - 1) / 68 + 1 + D.dep id + 6 ∧ l.g.nr = l.g.s * 72 + 197 ∧ IsEmpty l.g.Cv ∧ ∀ r, r.id = id →
      (∀ v, l.Meets [r] v → Z.Passes (.head r (l.dec [r] v).2.2)) ∧
      ∀ b u ys, (N.lay a.hR).Shows r u ys b → (framed R D.w).sys.Check r b → Z.Ties r ((fm R D.w).hd r.id b.y b.rt) →
        ∃ v, l.Meets [r] v ∧ (l.dec [r] v).2.2 = (fm R D.w).hd r.id b.y b.rt := by
  obtain ⟨b, c, h⟩ := HL.prog (q := M.gate) deg a.hp (headHL M N hN r0) (fun _ η => ((blank R D.w).1, (blank R D.w).2.1, η)) bat
  refine ⟨b.trans ?_, c.trans (congrArg _
    (show Nat.card ((Unit ⊕ Fin 30) ⊕ (Σ _ : Fin 6, Unit ⊕ Fin 15 ⊕ Unit) ⊕ Fin 2 × Fin 32) = _ by simp)), ?_, ?_⟩
  · show Nat.card (Σ g : Fin (D.dep id + 1) ⊕ Fin 6, Fin ((Sum.elim (Fin.cases (D.fl (64 + N.nO)) fun _ => 68) (fun _ => D.fl 64) g - 1) / 68 + 1)) = _
    simp [Fin.sum_univ_succ, show D.fl 64 = 68 by simp [Std.fl, Std.tl, N.eqs, padB_eq_fast, Fast.padB]]
  · have : IsEmpty ((Cut.head (M := M) N hN r0).test hκ).Ve :=
      inferInstanceAs (IsEmpty (Empty ⊕ (Empty ⊕ Empty) ⊕ (Σ _ : Fin 6, Empty ⊕ Empty ⊕ Empty) ⊕ Empty))
    exact netProg_linear _ _ _ bat
  rintro r rfl
  refine ⟨fun v m => Cut.sound (.head N hN r0) _ (y := .inr (.inl r)) ⟨r, rfl, rfl⟩ trivial m, fun b u ys s x t => ?_⟩
  obtain ⟨d, e⟩ := N.head_onto a.hR s
  rw [← e] at t ⊢
  exact (h [r] d rfl ⟨by have := (fm R D.w).honest_head (framed_is R D.w) x; rwa [← e] at this, t⟩).imp fun _ => .imp_right fun e => congrArg (·.2.2) e
/-- **Heads with p = 0**: the same with four names. -/
theorem lows_named {id} (N : LeafFmt sy D R id) (hN : N.nO = a.nO) (r0) : let l := (Cut.low (M := M) N hN r0).prog deg hκ bat
    l.g.s = (D.fl (64 + N.nO) - 1) / 68 + 1 + D.dep id + 4 ∧ l.g.nr = l.g.s * 72 + 163 ∧ IsEmpty l.g.Cv ∧
    ∀ r, r.id = id → V.par.pb (Z.stm r.hd).f.l = false → (∀ v, l.Meets [r] v → Z.Passes (.head r (l.dec [r] v).2.2)) ∧
      ∀ b u ys, (N.lay a.hR).Shows r u ys b → (framed R D.w).sys.Check r b → Z.Ties r ((fm R D.w).hd r.id b.y b.rt) →
        ∃ v, l.Meets [r] v ∧ (l.dec [r] v).2.2 = (fm R D.w).hd r.id b.y b.rt := by
  obtain ⟨b, c, h⟩ := HL.prog (q := M.gate) deg a.hp (lowHL M N hN r0) (fun _ η => ((blank R D.w).1, (blank R D.w).2.1, η)) bat
  refine ⟨b.trans ?_, c.trans (congrArg _
    (show Nat.card ((Unit ⊕ Fin 30) ⊕ (Σ _ : Fin 4, Unit ⊕ Fin 15 ⊕ Unit) ⊕ Fin 2 × Fin 32) = _ by simp)), ?_, ?_⟩
  · show Nat.card (Σ g : Fin (D.dep id + 1) ⊕ Fin 4, Fin ((Sum.elim (Fin.cases (D.fl (64 + N.nO)) fun _ => 68) (fun _ => D.fl 64) g - 1) / 68 + 1)) = _
    simp [Fin.sum_univ_succ, show D.fl 64 = 68 by simp [Std.fl, Std.tl, N.eqs, padB_eq_fast, Fast.padB]]
  · have : IsEmpty ((Cut.low (M := M) N hN r0).test hκ).Ve :=
      inferInstanceAs (IsEmpty (Empty ⊕ (Empty ⊕ Empty) ⊕ (Σ _ : Fin 4, Empty ⊕ Empty ⊕ Empty) ⊕ Empty))
    exact netProg_linear _ _ _ bat
  rintro r rfl o
  refine ⟨fun v m => Cut.sound (.low N hN r0) _ (y := .inr (.inl r)) ⟨r, rfl, rfl, o⟩ trivial m, fun b u ys s x t => ?_⟩
  obtain ⟨d, e⟩ := N.head_onto a.hR s
  rw [← e] at t ⊢
  exact (h [r] d ⟨rfl, o⟩ ⟨by have := (fm R D.w).honest_head (framed_is R D.w) x; rwa [← e] at this, t⟩).imp fun _ => .imp_right fun e => congrArg (·.2.2) e
/-- With ports of six words and climbs of three steps, as in the second stage, the two kinds of head have 11 and 13 calls. -/
theorem head_calls {id} (N : LeafFmt sy D R id) (hN : N.nO = a.nO) (r0) (fl : ∀ m, D.fl m = 68 * ((m + 71) / 68)) (h : N.nO = 192 ∧ D.dep id = 3) :
    ((Cut.low (M := M) N hN r0).prog deg hκ bat).g.s = 11 ∧ ((Cut.head (M := M) N hN r0).prog deg hκ bat).g.s = 13 :=
  ⟨(lows_named deg hκ bat N hN r0).1.trans (by rw [fl, h.1, h.2]), (heads_named deg hκ bat N hN r0).1.trans (by rw [fl, h.1, h.2])⟩
/-- **Full items**: a group alone (o = none) or with its approval. Inputs that meet the rows spell bodies that pass Check, Tie and the test on the pair.
Bodies in format that pass have such inputs, and these spell them wherever Check reads. -/
theorem full_named {id} {o : Option C.Ty} {Φ} (c : Kin (bytesB sy p D R a.hR) M (id :: o.toList) Φ) (fmt pt hpt phi) :
    let l := (Cut.full (a := a) c fmt pt hpt phi).prog deg hκ bat
    l.g.s = ∑ j, Nat.card (c.ver j).hl.Ca + 6 * ((D.fl 64 - 1) / 68 + 1) ∧
    l.g.nr = l.g.s * 72 + (∑ j, Nat.card (c.ver j).hl.t.Cn + Nat.card c.Cφ + 166) ∧
    ∀ z, let y : Shown (framed R D.w).sys := .inl z; let r := fun j => (recs y).getD j c.r0; (recs y).map (·.id) = id :: o.toList →
      (∀ v, l.Meets (recs y) v → Z.Passes (y.fill (l.dec (recs y) v))) ∧
      ∀ b : Fin _ → _, Φ (recs y) (fun j => (b j).y) → Z.Ties (r 0) ((fm R D.w).hd id (b ⟨0, Nat.succ_pos _⟩).y (b ⟨0, Nat.succ_pos _⟩).rt) →
        (∀ j, (c.lay j).Range (r j.1) ∧ (framed R D.w).sys.Check (r j.1) (b j) ∧ ∃ u ys, (c.lay j).Shows (r j.1) u ys (b j)) →
        ∃ v, l.Meets (recs y) v ∧ Agree (r 0) (l.dec (recs y) v).1 (b ⟨0, Nat.succ_pos _⟩) ∧
          Agree (r o.toList.length) (l.dec (recs y) v).2.1 (b (Fin.last _)) := by
  obtain ⟨y, z, h⟩ := HL.prog (q := M.gate) deg a.hp (fullHL c pt hpt) (fun _ b => (b ⟨0, Nat.succ_pos _⟩, b (Fin.last _), (blank R D.w).2.2)) bat
  refine ⟨y.trans ?_, z.trans (congrArg _
    (show Nat.card (((Σ j, (c.ver j).hl.t.Cn) ⊕ c.Cφ) ⊕ (Σ _ : Fin 6, Unit ⊕ Fin 15 ⊕ Unit) ⊕ Fin 2 × Fin 32) = _ by
      rw [Nat.card_sum, Nat.card_sum, Nat.card_sigma]; simp)), ?_⟩
  · show Nat.card (Σ g : (Σ j, (c.ver j).hl.Sg) ⊕ Fin 6, Fin ((Sum.elim (fun g => (c.ver g.1).hl.len g.2) (fun _ => D.fl 64) g - 1) / 68 + 1)) = _
    simp only [Nat.card_sigma, Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl, Sum.elim_inr, Nat.card_fin, sum_const, card_fin, smul_eq_mul]
  rintro ⟨o1, o'⟩ _ _ e
  refine ⟨fun v m => Cut.sound (.full c fmt pt hpt phi) _ (y := .inl (o1, o')) ⟨rfl, e⟩ trivial m, fun b f t s => ?_⟩
  have dm := ids c.r0 e
  choose d u w using fun j => (s j).2.2.elim fun _ q => q.elim fun _ q => (c.ver j).spells (dm j) (s j).1 q (s j).2.1
  obtain ⟨v, m, k⟩ := h _ (fun x => d x.1 x.2) dm ⟨⟨fun j => ⟨(s j).1, u j⟩, (funext fun j => (w j).1).symm ▸ f⟩,
    (congrArg (fun y : (bytes C).Port => Tie (Z.stm o1.rc.hd).f (Z.no o1.rc.hd (grp o1.rc)) (Z.port y.1)) (w ⟨0, Nat.succ_pos _⟩).1).mpr t⟩
  exact ⟨v, m, congrArg (·.1) k ▸ w ⟨0, _⟩, congrArg (·.2.1) k ▸ w (Fin.last _)⟩
/-- **Tops**, on the shared calls of a table. Inputs that meet the rows spell a body that passes Check. If the table asks no more than Check,
a body in format that passes, with roots no deeper than the climbs laid out, has such inputs, and these spell it wherever Check reads. -/
theorem tops_named {id Φ} {Ca Sc : Type} [Fintype Ca] [Fintype Sc] (c : Kin (bytesB sy p D R a.hR) M [id] Φ) (fmt) {T : Tab B K _ _ _ Ca Sc} {ub}
    (m : T.Has ub c.all) : let l := (Cut.top (a := a) c fmt m).prog deg hκ bat
    l.g.s = Nat.card Ca ∧ l.g.nr = Nat.card Ca * 141 + Nat.card Sc ∧ ∀ r, r.id = id →
      (∀ v, l.Meets [r] v → (framed R D.w).sys.Check r (l.dec [r] v).1) ∧
      (m.Exact → (∀ l y, Φ l y) → ∀ b u ys, (c.lay ⟨0, one_pos⟩).Range r → (c.lay ⟨0, one_pos⟩).Shows r u ys b → (framed R D.w).sys.Check r b →
        ∃ v, l.Meets [r] v ∧ Agree r (l.dec [r] v).1 b) := by
  obtain ⟨-, -, y, z⟩ := Net.prog_sizes (n := (Cut.top (a := a) c fmt m).net) deg a.hp (T.hlin _ ub hκ) bat
  refine ⟨y, z.trans ?_, fun r e => ⟨fun v x => Cut.sound (.top c fmt m) _ (y := .inr (.inr (.mk r (fun _ => none) fun _ j => j.elim0)))
    ⟨_, rfl, e⟩ trivial x, fun ex t b u ys n s w => ?_⟩⟩
  · show Nat.card Ca * 4 + Nat.card ((Ca × Fam) ⊕ Sc) = _
    simp; ring
  have dm := ids c.r0 (l := [r]) (congrArg ([·]) e)
  have : ∀ j, (c.lay j).Range ([r].getD j c.r0) ∧ ∃ d, (framed R D.w).sys.Check ([r].getD j c.r0) ((c.lay j).body ([r].getD j c.r0) d) ∧
      Agree r ((c.lay j).body ([r].getD j c.r0) d) b := fun
    | ⟨0, _⟩ => ⟨n, (c.ver _).spells e n s w⟩
  choose n d w g using this
  obtain ⟨_, _, x, k⟩ := m.net_runs (fun _ b => (b ⟨0, one_pos⟩, (blank R D.w).2)) ex (u := fun x => d x.1 x.2) dm ⟨fun j => ⟨n j, w j⟩, t _ _⟩
  obtain ⟨v, q, f⟩ := Net.prog_meets (n := (Cut.top (a := a) c fmt m).net) deg a.hp (T.hlin _ ub hκ) bat x
  exact ⟨v, q, ((congrArg (·.1) f).trans (congrArg (fun u => c.all.body [r] u ⟨0, one_pos⟩) k)).symm ▸ g ⟨0, one_pos⟩⟩
/-- The type's program has stride s and n rows, which items in Fit can meet. -/
def Cut.Closes (i : Cut a M) (Fit : Shown (framed R D.w).sys → Prop) (s n : ℕ) : Prop := let l := i.prog deg hκ bat
  l.g.s = s ∧ l.g.nr = n ∧ ∀ y, i.kind y → Fit y → ∃ v, l.Meets (recs y) v
variable {deg hκ bat} in
theorem Cut.Closes.mono {i : Cut a M} {Fit Fit' s n} (h : i.Closes deg hκ bat Fit s n) (f : ∀ y, i.kind y → Fit' y → Fit y) :
    i.Closes deg hκ bat Fit' s n := h.imp_right (.imp_right fun x y k u => x y k (f y k u))
theorem head_closes {id} (N : LeafFmt sy D R id) (hN : N.nO = a.nO) (r0) : let s := (D.fl (64 + N.nO) - 1) / 68 + 1 + D.dep id + 6
    (Cut.head (M := M) N hN r0).Closes deg hκ bat (fun y => ∀ r, y = .inr (.inl r) → ∃ b u ys, (N.lay a.hR).Shows r u ys b ∧ (framed R D.w).sys.Check r b ∧
      Z.Ties r ((fm R D.w).hd r.id b.y b.rt)) s (s * 72 + 197) := by
  obtain ⟨x, y, -, h⟩ := heads_named deg hκ bat N hN r0
  refine ⟨x, x ▸ y, ?_⟩
  rintro _ ⟨r, rfl, e⟩ f
  obtain ⟨b, u, ys, s, c, t⟩ := f r rfl
  exact ((h r e).2 b u ys s c t).imp fun _ => And.left
theorem low_closes {id} (N : LeafFmt sy D R id) (hN : N.nO = a.nO) (r0) : let s := (D.fl (64 + N.nO) - 1) / 68 + 1 + D.dep id + 4
    (Cut.low (M := M) N hN r0).Closes deg hκ bat (fun y => ∀ r, y = .inr (.inl r) → ∃ b u ys, (N.lay a.hR).Shows r u ys b ∧ (framed R D.w).sys.Check r b ∧
      Z.Ties r ((fm R D.w).hd r.id b.y b.rt)) s (s * 72 + 163) := by
  obtain ⟨x, y, -, h⟩ := lows_named deg hκ bat N hN r0
  refine ⟨x, x ▸ y, ?_⟩
  rintro _ ⟨r, rfl, e, o⟩ f
  obtain ⟨b, u, ys, s, c, t⟩ := f r rfl
  exact ((h r e o).2 b u ys s c t).imp fun _ => And.left
theorem full_closes {id} {o : Option C.Ty} {Φ} (c : Kin (bytesB sy p D R a.hR) M (id :: o.toList) Φ) (fmt pt hpt phi) :
    let s := ∑ j, Nat.card (c.ver j).hl.Ca + 6 * ((D.fl 64 - 1) / 68 + 1)
    (Cut.full (a := a) c fmt pt hpt phi).Closes deg hκ bat (fun y => ∃ b : Fin _ → _, Φ (recs y) (fun j => (b j).y) ∧
      Z.Ties ((recs y).getD 0 c.r0) ((fm R D.w).hd id (b ⟨0, Nat.succ_pos _⟩).y (b ⟨0, Nat.succ_pos _⟩).rt) ∧ ∀ j, let r := (recs y).getD j.1 c.r0
        (c.lay j).Range r ∧ (framed R D.w).sys.Check r (b j) ∧ ∃ u ys, (c.lay j).Shows r u ys (b j)) s
      (s * 72 + (∑ j, Nat.card (c.ver j).hl.t.Cn + Nat.card c.Cφ + 166)) := by
  obtain ⟨x, y, h⟩ := full_named (a := a) deg hκ bat c fmt pt hpt phi
  refine ⟨x, x ▸ y, ?_⟩
  rintro (z | _) ⟨k, e⟩ ⟨b, f, t, s⟩
  exacts [((h z e).2 b f t s).imp fun _ => And.left, nomatch k]
theorem top_closes {id Φ} {Ca Sc : Type} [Fintype Ca] [Fintype Sc] (c : Kin (bytesB sy p D R a.hR) M [id] Φ) (fmt) {T : Tab B K _ _ _ Ca Sc} {ub}
    (m : T.Has ub c.all) (ex : m.Exact) (t : ∀ l y, Φ l y) :
    (Cut.top (a := a) c fmt m).Closes deg hκ bat (fun y => ∀ o, y = .inr (.inr o) → ∃ b u ys, (c.lay ⟨0, one_pos⟩).Range o.rc ∧
      (c.lay ⟨0, one_pos⟩).Shows o.rc u ys b ∧ (framed R D.w).sys.Check o.rc b) (Nat.card Ca) (Nat.card Ca * 141 + Nat.card Sc) := by
  obtain ⟨x, y, h⟩ := tops_named (a := a) deg hκ bat c fmt m
  refine ⟨x, y, ?_⟩
  rintro _ ⟨o, rfl, e⟩ f
  obtain ⟨b, u, ys, n, s, w⟩ := f o rfl
  exact ((h _ e).2 ex t b u ys n s w).imp fun _ => And.left
omit bat in
/-- Such types, each for the records in on, make a block proof on their programs, which has calls on an oracle with answers of any length m.
From some m on, it accepts any small list of items in Fit. -/
theorem cells_exist [CharP K 2] {Bs Ty : Type} [Field Bs] [Fintype Bs] [Algebra Bs K] (cut : Ty → Cut a M) (on : Ty → List R.sys.Rec → Prop) {bat : Ty → Bool} {Fit : Ty → _}
    (s n : Ty → ℕ) (h : ∀ τ, (cut τ).Closes deg hκ (bat τ) (Fit τ) (s τ) (n τ)) (cB : Fintype.card Bs = 2 ^ 32) (cK : Fintype.card K = 2 ^ 128) (cι : Fintype.card Yy = 320)
    (G0 : Spec (framed R D.w).sys) : ∃ (t : Cells a M Bs K (Fin 128) K) (e : t.Ty ≃ Ty) (G : ℕ → _) (u : ∀ m, t.Calls (G m)),
      (t.cut = cut ∘ e ∧ ∀ τ, (t.laid τ).on = on (e τ) ∧ (t.laid τ).g.s = s (e τ)) ∧ t.Named deg hκ (bat ∘ e) ∧ ∀ x, Small s n x →
      (∀ z ∈ x, ∀ y ∈ z.2, ((cut z.1).kind y ∧ on z.1 (recs y)) ∧ Fit z.1 y) → ∀ᶠ m in .atTop, ∃ H, ∀ z ∈ x, ∀ y ∈ z.2, (u m).closer.seals.V9 (some ∘ H) y := by
  choose Y _ Sg κ b c using fun E : {E // E ∈ Seal.ents} => have h := Seal.ents_hold _ E.2
    built_shuts cB cK rfl h.last h.shape.2.2.1.2.2 _ h.shape.2.2.2 h.inner
  choose gs gn h using h
  let β := finBasisOfFinrankEq F2 K (dim7 cK)
  let t : Cells a M Bs K (Fin 128) K :=
    { Ty := Ty, Ex := Unit, cut := cut, laid := fun τ => (cut τ).prog deg hκ (bat τ) (on τ), ord := fun _ => default, ι := .refl _
      em := .of (NarrowNodeRig.emb (by simp [cι])) _ _ (fun _ => rfl) fun _ => rfl, sb := NarrowNodeRig.emb (by simp [cι])
      jb := NarrowNodeRig.emb (by simp), e := β, es := β.traceDual
      dual := fun j j' => by rw [β.trace_traceDual_mul]; try simp [eq_comm]
      cards := ⟨cB, cK⟩, Y := Y, Sg := Sg, built := b, κ := κ }
  refine ⟨t, .refl _, t.types.wide (blank R D.w) G0, fun m => {t.types.closer (blank R D.w) G0 m with}, ⟨rfl, fun τ => ⟨rfl, gs τ⟩⟩, fun _ => rfl, fun x sm f => ?_⟩
  obtain ⟨ζ, met, k⟩ := t.types.fills () (x := x) (by rwa [← funext gs, ← funext gn] at sm) fun z m y u => ⟨(f z m y u).1, h _ _ (f z m y u).1.1 (f z m y u).2⟩
  refine (t.types.closer_closes (blank R D.w) G0 ζ (fun E => c E 0) met).mono fun m c => ?_
  obtain ⟨H, u⟩ := lucky (t.types.wide (blank R D.w) G0 m).μ
  exact ⟨H, fun z i y j => (k z i y j).elim ((c H u).2 _)⟩
end Frame
end
variable {B K' ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Algebra F2 B] [Algebra B K'] [Fintype B] [Fintype K'] [Fintype ι]
  [Field E] [Algebra E B] [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg]
  {C : Car} [Algebra F2 C.K] [Algebra B C.K] [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Algebra E C.K]
  {T : NarrowNodeRig.Rig B K' C.K ι} {D : Std C} {R : Kit (bytes C)} {V : Side C.K} {Z : Reads ((fm R D.w).heads (framed_is R D.w)) V.par}
namespace NarrowNodeRig.Rig
/-- The rig's sponge, with ports of four words. -/
noncomputable def base (hR : R.h = hB T.sy T.P.p) (hV : V.fill = D.fill ∧ ∀ s, V.H s = hB T.sy T.P.p (31, s)) {π} (lo : Low (K := C.K) T.sy π)
    (po : Z.port = port4 T.sy) : Base ι T.P.p T.sy Z :=
  ⟨hR, hV, π, lo, Kec.flip.trans T.P.sg, T.P.kp, T.P.kp_eq, 128, _, fun s _ => po ▸ port4_eq T.sy s⟩
/-- Heads, groups and pairs on the rig. -/
theorem leaf_cuts {a : Base ι T.P.p T.sy Z} (nO : a.nO = 128) {g ap} (G : T.Grp D a.hR g) {p : Plan E B C.K Gc Gs Cs Sp Tg rowP} {W}
    (A : T.App (p := p) D a.hR W ap) (lay : ∀ id, Lay (bytesB T.sy T.P.p D R a.hR) id) (lg : lay g = G.lay a.hR) (la : lay ap = A.lay a.hR)
    (pc : ∀ y y', y.2.1 = y'.2.1 → Z.pc y = Z.pc y') (r0 : (bytes C).Rec) (bat : Bool) (τ : Option Bool)
    (fl : ∀ m, D.fl m = 68 * ((m + 71) / 68)) (nt : G.nt = Nat.rec 2048 (fun i _ => ntG i) ∧ A.nt = Nat.rec 2048 fun i _ => ntA i)
    (h : R.sys.last g = 6 ∧ R.sys.last ap = 2 ∧ G.nO = 128 ∧ A.nO = 0 ∧ G.nS = 512 ∧ A.nS = 177 ∧ D.dep g = 3 ∧ D.dep ap = 0 ∧ R.depth g = 10 ∧
      R.depth ap = 4 ∧ Nat.card G.Q = 40 ∧ Nat.card A.Q = 37) :
    ∃ (i : Cut a (T.NN T.p1)) (s n : ℕ), (s ≤ 1704 ∧ n ≤ 2 ^ 17) ∧ i.kind = leafKind g ap τ ∧ i.Closes (M := T.NN T.p1) T.N0ok.deg T.κ.linearIndependent bat (Fit lay Z) s n := by
  have f : D.fl 64 = 68 := fl _
  have z : Nat.card G.ver.hl.Ca + Nat.card A.ver.hl.Ca ≤ 1698 ∧ Nat.card G.ver.hl.t.Cn + Nat.card A.ver.hl.t.Cn ≤ 4000 ∧
      D.fl (64 + G.nO) + D.dep g ≤ 999 := by
    rw [(G.sizes a.hR _).1, (G.sizes a.hR _).2, (A.sizes a.hR _).1, (A.sizes a.hR _).2, h.1, h.2.1,
      show Nat.card G.ver.t.Cn = Nat.card (Unit ⊕ Fin 5 ⊕ G.Q) from rfl, show Nat.card A.ver.t.Cn = Nat.card (Fin 3 ⊕ Fin 37 × Fin 4 ⊕ Fin 37) from rfl]
    simp only [fl, nt, h, G.pc, A.pc, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_unique]
    decide
  have hN : G.nO = a.nO := h.2.2.1.trans nO.symm
  rcases τ with _ | _ | _
  · refine ⟨.head G.toLeafFmt hN r0, _, _, ?_, funext fun _ => rfl, (head_closes (M := T.NN T.p1) T.N0ok.deg _ bat G.toLeafFmt hN r0).mono ?_⟩
    · omega
    rintro _ ⟨x, rfl, rfl⟩ ⟨b, f, t⟩ _ ⟨⟩
    rw [Fine, lg] at f
    exact ⟨b, f.2.2.imp fun _ => .imp fun _ s => ⟨s, f.2.1, t⟩⟩
  · refine ⟨_, _, _, ?_, ?_, (full_closes (a := a) (M := T.NN T.p1) T.N0ok.deg _ bat (o := none) (G.one r0) (fun | ⟨0, _⟩ => ⟨_, rfl⟩) G.pt
      (fun _ _ => ⟨hN ▸ G.by_len _ 0 2, G.pt_eq _⟩) fun _ _ _ => fun | ⟨0, _⟩ => rfl).mono ?_⟩
    swap; · rfl
    · rw [f]
      exact (by omega : ∀ x y w, x = Nat.card G.ver.hl.Ca → y = Nat.card G.ver.hl.t.Cn → w = 0 → x + 6 ≤ 1704 ∧ (x + 6) * 72 + (y + w + 166) ≤ 2 ^ 17)
        _ _ _ (Fin.sum_univ_one _) (Fin.sum_univ_one _) (Nat.card_of_isEmpty (α := Empty))
    rintro (⟨o, _⟩ | _) ⟨l, e⟩ f <;> cases l
    obtain rfl := (List.cons.inj e).1
    obtain ⟨b, f, t, -⟩ := f
    rw [Fine, lg] at f
    exact ⟨fun _ => b, trivial, t, fun | ⟨0, _⟩ => f⟩
  · refine ⟨_, _, _, ?_, ?_, (full_closes (a := a) (M := T.NN T.p1) T.N0ok.deg _ bat (o := some ap) (G.two A r0) (fun | ⟨0, _⟩ => ⟨_, rfl⟩ | ⟨1, _⟩ => ⟨_, rfl⟩)
      G.pt (fun _ _ => ⟨hN ▸ G.by_len _ 0 2, G.pt_eq _⟩) fun _ _ e => fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => pc _ _ e).mono ?_⟩
    swap; · rfl
    · rw [f, show ∑ j, _ = Nat.card G.ver.hl.Ca + Nat.card A.ver.hl.Ca from Fin.sum_univ_two _, show ∑ j, _ = Nat.card G.ver.hl.t.Cn +
        Nat.card A.ver.hl.t.Cn from Fin.sum_univ_two _, show Nat.card (G.two A r0).Cφ = 7 from Nat.card_fin 7]
      omega
    rintro (⟨o, _ | o'⟩ | _) ⟨l, e⟩ f <;> cases l
    · cases (List.cons.inj e).2
    obtain rfl := (List.cons.inj e).1
    obtain rfl := (List.cons.inj (List.cons.inj e).2).1
    obtain ⟨b, f, t, u⟩ := f
    obtain ⟨b', f', u⟩ := u o' rfl
    rw [Fine, lg] at f
    rw [Fine, la] at f'
    exact ⟨![b, b'], u, t, fun | ⟨0, _⟩ => f | ⟨1, _⟩ => f'⟩
end NarrowNodeRig.Rig
end LoggedLedger
