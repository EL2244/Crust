import LedgerRules.BranchPinTest
import SignerRow.Blake3Instances
/-! The end theorems without GoodX or a decoder. A theft gives a forged key proof for the real hash: a record that R accepts on BLAKE3, for a blinded key H_202(al, tk) opened in the link, on a message that the device of tk never signed. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 20000
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {net : UInt64} {chid : W4} (o : Ops W4) (P : Par) {Hs : Hist} (d : Nat) (Row : W4 → W4 × W4 → Prop) (B : List (Call W4))
def OpJ (o : Ops W4) (Row : W4 → W4 × W4 → Prop) (B : List (Call W4)) (f k : W4) : Prop := ∃ al, Row f (o.H 202 [al, k], al) ∧ (202, [al, k]) ∈ B
def MetJ (D : List (Call W4)) (f au : W4) : Prop := ∀ p : Quo W4, polQ o d 1 p ⊆ D → p.au o d = au → MetE p (OpJ o Row B f)
def CelJ (b : Hd W4) (k : Nat) : Prop := let c := UInt64.ofNat b.As.length; ∃ au z r bl, bl.length = P.C ∧ oaC o P au z r bl 0 c ⊆ B ∧ (b.spub o P k).A = openA (val o) P au z r bl 0 c ∧
  ∀ D, B ⊆ D → NC o.H (zero o) D → MetJ o d Row B D (labU o P b) au
variable {o P} (F : Fam o P Hs) (X : List (Nat × Fact W4 × Wit W4)) (ch : List (Blk W4 × List (Mt W4))) (h : Hon W4) (as : List (W4 × W4))
/-- the back end's duty -/
def BuiltJ : Prop := ∀ l s, l :: s <:+ ch → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let t := s.length
  CelJ o (F.at' t) d Row B y.1.toHd k ∧ Lifted o (F.at' t) B (fun z => ∃ v, (t, v) ∈ X ∧ v.1.item o = z.1) y.1 y.2.2 k
variable (o P Hs) in
/-- no event on words; under each shown nullifier max(1, t) places have a record of the row files, from a press or on a label never signed -/
def Hon.SafeJ (J : Nat) : Prop := Words o P Hs (fun _ => True) J ch (h.notes.map (·.1)) (h.runs.map (·.2)) ∧
  (∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → let f := labU o P b.toHd
    MetE x.2 fun k => OpJ o Row B f k ∧
      ((∃ r ∈ h.runs, r.1.2 = k ∧ r.2.1 = x.1.1.au ∧ Agree o P b r.2.2 ∧ x.1.2 ∈ r.2.2.acts true) ∨ ∀ r ∈ h.runs, r.1.2 = k → r.2.2.tau = none → itemS (val o) (cellQ o P r.2.2) ≠ f)) ∧
  ∀ r ∈ h.runs, ∀ p : Quo W4, polQ o d 1 p ⊆ B → p.au o d = r.2.2.tau.getD r.2.1 → ∀ l ∈ ch, ∀ y ∈ l.1.flatten, ∀ x ∈ cov o P r.2.2, x.A ∈ y.1.As → MetE p (OpJ o Row B (labU o P y.1.toHd))
variable (o P) in
/-- what stands for a signature: cell 0 of a mined body, Met on its item -/
def SwJ (D : List (Call W4)) (au : W4) (z : SPub W4 U) : Prop := (∃ b ∈ bodies (ch.map (·.1)), z = b.spub o P 0) ∧ factC o (.s z) ⊆ D ∧ MetJ o d Row B D (itemS (val o) z) au
variable {β : Type} (G : β → W4) (enc : Call W4 → β) (net chid)
/-- the V units witness the chain (WitClean: the ledger laws) and SafeJ holds, or the finder, on clear calls and at most two units, breaks G (history) or BLAKE3 -/
def EndJ : Prop := let J := P.x ch.length + 2
  let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ (h.calls d F J ++ (as.map tkC ++ h.runs.flatMap (fun r => factC o (.s (cellQ o P r.2.2))) ++
    (bodies (ch.map (·.1))).map fun b => (DomainTagNumber.msg, [b.m o P, (val o).n2 0 (.ofNat b.As.length)])))); let D := C ++ X.flatMap (cu1 F)
  OrBreak G enc o.H (zero o) (clear2 F ch) X (cu2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cu1 F)
    (WitClean F.boxed (ViaE o P (SwJ o P d Row B ch D) D) ch D (clear2 F ch ++ X.flatMap (cu2 F)) ∧ h.SafeJ o P Hs d Row B ch J))
variable {d Row B F X ch as G enc net chid}
omit h
/-- THE WHOLE STATEMENT, at the node; any schedule -/
theorem whole_J {dom Ln s hon} (hP : P.Ok) (ro : Reads o net chid G enc dom) (tg : ∀ t, (F.N t).sc.core.Tg) (hB : Tg B) (d1 : ∀ a ∈ clear2 F ch, dom a) (d2 : ∀ x ∈ X, ∀ a ∈ cu2 F x, dom a) (h : NodeO o P Hs F.sch Ln ch s)
    (tr : ∀ x ∈ X, (∃ v, x.2.1 = .v v) ∧ (R o (F.at' x.1) (upH Hs (F.h x.1)) box x.2.1 x.2.2).isSome) (bt : BuiltJ d Row B F X ch) (fr : NC o.H (zero o) B → Fresh ch) (ho : hon.Ok d F) : EndJ net chid d Row B F X ch hon as G enc := by
  unfold EndJ; intro J; dsimp only
  generalize eC : stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ _ = C
  refine (node_break (F := F.boxed) (B := C) hP ro (eC ▸ Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, hB⟩, Tg_app.2 ⟨Hon.tg tg _ _, Tg_app.2 ⟨Tg_app.2 ⟨forall_mem_map.2 fun _ _ => (by decide : ledgerTag 201), Tg_flat fun _ => factC_tg _⟩, forall_mem_map.2 fun _ _ => (by decide : ledgerTag DomainTagNumber.msg)⟩⟩⟩)
    (fun x _ => Tg_app.2 ⟨factC_tg _, witC_tg (tg x.1) _⟩) d1 d2 h fun nc => ?_).imp (·.imp fun w => ⟨w, ?_⟩)
  all_goals
    obtain ⟨D, eD⟩ : ∃ D, clear1 F ch ++ C ++ X.flatMap (cu1 F) = D := ⟨_, rfl⟩
    have sC : C ⊆ D := fun _ q => eD ▸ mem_append_left _ (mem_append_right _ q)
    have sX : ∀ x ∈ X, cu1 F x ⊆ D := fun x m _ q => eD ▸ mem_append_right _ (mem_flatMap.2 ⟨x, m, q⟩)
    rw [← eC] at sC; simp only [append_subset] at sC
  · replace nc : NC o.H (zero o) D := eD ▸ nc
    have c : Cx o P D := ⟨nc, ro.num, hP⟩
    refine ⟨fr (nc.mono sC.1.2), fun l s e y my f mf => ?_⟩
    show ∃ w, True1 _ _ _ _ (ViaE o P (SwJ o P d Row B ch (clear1 F ch ++ C ++ X.flatMap (cu1 F))) (clear1 F ch ++ C ++ X.flatMap (cu1 F))) _ ∧ _ ⊆ clear1 F ch ++ C ++ X.flatMap (cu1 F) ∧ _; rw [eD]
    have c' := cx (F := F) c s.length
    obtain ⟨k, mk, m⟩ := mem_flatMap.1 mf
    simp only [c'.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · obtain ⟨a, ls, u, lc, ic, ⟨g, w⟩, m, q⟩ := (bt l s e y my k (mem_range.1 mk)).2
      obtain ⟨⟨_, ⟨⟩⟩, t1⟩ := tr _ m; have t3 := append_subset.1 (sX _ m); obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
      cases lane_cover (b := y.1) (a := a) (f := .v (y.1.vpub o _ a k)) c' t3.1 (cons_subset.2 ⟨sC.1.1 (stmtC_sub e (mem_append_left _ (mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨_, mem_flatMap.2 ⟨y, mq, mf⟩, .head _⟩⟩⟩))),
        cons_subset.2 ⟨sC.1.2 ic, nil_subset _⟩⟩) q nofun (mem_flatMap.2 ⟨k, mk, by simp [c'.ok.on]⟩)
      cases w with
      | v l0 w =>
        refine ⟨.v (ls ++ l0) w, ⟨?_, nofun⟩, fun z m => ?_, fun _ z => mem_append_right _ (mem_flatMap.2 ⟨_, m, z⟩)⟩
        · simp only [R] at t1 ⊢; rw [show (y.1.vpub o _ y.2.2 k).anc = y.2.2 from rfl, unlift_app u]; exact t1
        · simp only [witC, liftC, flatMap_append, mem_append] at m
          rcases m with (m | m) | m
          exacts [sC.1.2 (lc m), t3.2 (mem_append_left _ m), t3.2 (mem_append_right _ m)]
      | _ => cases t1
    · have lt := mem_range.1 mk; have sh := h.short l (e.subset (.head _)) y my; obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
      obtain ⟨au, z, r, bl, b1, b2, b3, b4⟩ := (bt l s e y my k lt).1; obtain ⟨_, _, _, _, a1, a2, a3, -⟩ := (bt l s e y my 0 (by omega)).1
      have mb : y.1 ∈ bodies (ch.map (·.1)) := mem_flatMap.2 ⟨l.1, mem_reverse.2 (mem_map_of_mem (e.subset (.head _))), mem_map_of_mem my⟩
      have b2 := List.Subset.trans b2 sC.1.2; simp only [oaC, rkC, cons_subset] at b2; simp [Hd.short] at sh
      have cs : callsS o (F.at' s.length) (y.1.spub o (F.at' s.length) k) ⟨au, alOf o _ z 0 (.ofNat y.1.As.length), r, bl, 0, .ofNat y.1.As.length, []⟩ ⊆ D :=
        append_subset.2 ⟨cons_subset.2 ⟨b2.2.2.1, cons_subset.2 ⟨b2.2.1, cons_subset.2 ⟨sC.2.2.2 (mem_map_of_mem mb), nil_subset _⟩⟩⟩, b2.2.2.2⟩
      refine ⟨.s ⟨au, alOf o (F.at' s.length) z 0 (.ofNat y.1.As.length), r, bl, 0, .ofNat y.1.As.length, []⟩, ⟨R_box b1 rfl ⟨b3, ⟨UInt64.zero_le, ?_⟩, rfl⟩, ?_⟩, cs, nil_subset _⟩
      · show UInt64.ofNat k < UInt64.ofNat _; rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega
      rintro _ _ ⟨⟩ ⟨⟩
      refine ViaE.up c ((ViaE.of c' cs).2 ⟨y.1.spub o P 0, rfl, ⟨⟨_, mb, rfl⟩, fun _ z => sC.1.1 (stmtC_sub e (mem_append_left _ (mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨_,
        mem_flatMap.2 ⟨y, mq, mem_flatMap.2 ⟨0, mem_range.2 (by omega), mem_append_right _ (by rw [c'.ok.on]; exact .head _)⟩⟩, z⟩⟩⟩))), b4 D sC.1.2 nc⟩, fun q ⟨⟨_, _, dv⟩, ne⟩ x => ?_⟩)
      have := c'.dev_open dv (length_pos_iff.2 ne) (List.Subset.trans a2 sC.1.2) a1 ((congrArg (·.A) x).trans a3)
      show msgOf (val o) _ (y.1.spub o P 0).m 0 _ = _
      rw [SReq.msg, ← x, ← this.1, ← this.2]; rfl
  obtain ⟨_, w⟩ := w
  change WitS _ (ViaE o P (SwJ o P d Row B ch (clear1 F ch ++ C ++ X.flatMap (cu1 F))) (clear1 F ch ++ C ++ X.flatMap (cu1 F))) (clear1 F ch ++ C ++ X.flatMap (cu1 F)) _ at w; rw [eD] at w
  have c : Cx o P D := w.1
  have n := fun x m => append_subset.1 fun _ q => sC.2.1 (mem_append_left _ (mem_flatMap.2 ⟨x, m, q⟩))
  have lg : ∀ r ∈ hon.runs, Ran o P D r.2 ∧ r.2.2.cells ≠ [] := fun r m => by
    obtain ⟨_, _, _, _, s, e⟩ := ho.2 r m
    have := c.ran (N := F.N r.1.1) (cx c r.1.1) s fun _ q => sC.2.1 (mem_append_right _ (mem_flatMap.2 ⟨r, m, e ▸ q⟩))
    exact ⟨by rwa [e] at this, sign_some (F.ok _) s⟩
  have v := w.wordsE (J := J) (Hn := hon.notes.map (·.1)) (Lg := hon.runs.map (·.2)) (forall_mem_map.2 fun x m => by exact ⟨(ho.1 x m).1, (n x m).1⟩) (forall_mem_map.2 lg) (by omega)
  refine ⟨v.1, fun x m l b mb g mg e => ?_, fun z mz p pc e l ml y my => forall_mem_map.2 fun i li m => ?_⟩
  · obtain ⟨_, p, ⟨⟨b', mb', rfl⟩, f, s⟩, q⟩ := v.2 _ (mem_map_of_mem m) l b mb g mg e
    cases inj_on_of_nodup_map v.1.replay mb' mb p
    refine (s _ (n x m).2 (ho.1 x m).2).imp fun _ r => ⟨r, Classical.or_iff_not_imp_left.2 fun no z mz kz tz ez => no ⟨z, mz, kz, q _ (mem_map_of_mem mz) tz ?_⟩⟩
    · have g := (c.nc.args (sC.2.2.1.2 (mem_flatMap.2 ⟨z, mz, .head _⟩)) (f (.head _)) ez).2
      simp only [cons.injEq, and_true] at g; have := c.num.n g.2.2.1
      generalize cellQ .. = y, b.spub o P 0 = y' at g this; cases y; cases y'; simp_all
  · obtain ⟨u, s, rfl⟩ := append_of_mem ml; obtain ⟨⟨⟨_, dv⟩, _⟩, _⟩ := lg z mz; have c' := cx (F := F) c s.length
    obtain ⟨k, lt, ek⟩ := mem_iff_getElem.1 m
    obtain ⟨au, _, _, _, b1, b2, b3, b4⟩ := (bt l s (suffix_append ..) y my k lt).1
    obtain ⟨⟨lk, q1, q2, q3, _⟩, q4, -⟩ := (c'.dev c (e ▸ dv)).cell i _ (getElem?_eq_getElem (mem_range.1 li))
    simp only [Hd.spub, getD_eq_getElem?_getD, q1, getElem?_eq_getElem lt, Option.getD_some] at ek b3
    exact b4 D sC.1.2 c.nc p (List.Subset.trans pc sC.1.2) (c'.oa (List.Subset.trans b2 sC.1.2) q4 (q3 ▸ q2.1 (.tail _ (.head _))) b1 (b3.symm.trans (ek.trans (by rw [← q3]; rfl)))).1.symm
end LedgerRules.Safe
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
section
variable {o : Ops W4} {P : Par} {D : Cs W4} {Row : W4 → W4 × W4 → Prop}
theorem juJ {d rr k B j a u} {y : Body W4} (nj : Safe.NumInj o) (nc : NC o.H (zero o) D) (hr : ∀ f u al, rr f u = true → Row f (u, al)) (m : (buOf o P y a u).v o k ∈ D) (p : rr (labU o P y.toHd) u = true)
    (l : LeafU o P d rr D (y.spub o P j).A (hc o ((buOf o P y a u).v o k))) : CelJ o P d Row (B ++ D.filter (ledgerTag ·.1)) y.toHd j := by
  obtain ⟨au, z, r, bl, c, l1, l2, l3, ⟨_, _, _, l4, l5⟩, u', x, _, _, f1, f2, f3⟩ := l
  have e := (nc.args m l4 l5).2; have f := (nc.args m f1 f2).2; simp only [Bu.v, buOf, length_map, length_range, cons.injEq] at e f
  obtain ⟨rfl, rfl, -⟩ := f; cases nj.n e.2.2.1
  have s : ∀ c ∈ D, ledgerTag c.1 → c ∈ B ++ D.filter (ledgerTag ·.1) := fun c a b => mem_append_right _ (mem_filter.2 ⟨a, decide_eq_true b⟩)
  refine ⟨au, z, r, bl, l1, fun c q => s c (l2 q) ((show Tg (oaC ..) by unfold oaC rkC; tg) c q), l3, fun D' i n q q1 q2 => ?_⟩
  obtain ⟨t, t1, t2, t3⟩ := f3 D' (fun c a b => i (s c a b)) n q q1 q2
  refine ⟨t, t1, length_pos_iff.1 (by simp at t2; omega), by simp at t2; omega, fun i v => (t3 i v).2.imp fun _ => .imp_right fun ⟨al, a, b⟩ => ?_⟩
  exact ⟨al, hr _ _ _ (b.elim id (· ▸ p)), s _ a (by decide : ledgerTag 202)⟩
end
variable {net : UInt64} {chid pk : W4} {Row : W4 → W4 × W4 → Prop} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {s : St W4 (Win W4 × Ch W4)} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
def OwedJ (Row : W4 → W4 × W4 → Prop) (o : Ops W4) (P : Par) (a d m dp : Nat) (B D : Cs W4) (vs : List (View W4)) (as : List (Anc W4)) (us : List (Step W4)) (p : Pack W4) : Prop :=
  TwoLoose o P d m dp D vs as us ∧ (∀ s ∈ us, s.calls o ⊆ D) ∧ ∀ y ∈ p, ∀ j < y.1.As.length, Held o P (outQuad P true d m) box us (.v (y.1.vpub o P y.2.2 j)) ∧ CelJ o P a Row (B ++ D.filter (ledgerTag ·.1)) y.1.toHd j
/-- V units read off the steps give EndJ for all honest holdings and asks -/
def EndCJ (net : UInt64) (chid pk : W4) (Kp : List U → W4) (P : Par) (a : Nat) (v0 : Nat → Dial) (Row : W4 → W4 × W4 → Prop) (ch : List (Blk W4 × List (Mt W4))) (s : St W4 (Win W4 × Ch W4)) (B D : Cs W4) (vs : List (View W4))
    {β : Type} (Q : List (Nat × Pack W4 × β)) (us : Nat × Pack W4 × β → List (Step W4)) (R : Nat) (k : DialOk P fun t => { v0 t with R := R }) : Prop :=
  let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let C := B ++ D.filter (ledgerTag ·.1)
  ChainS o P (({ v0 0 with R := R } : Dial).h P) F.sch (ch.map (Fam.mb o)) s ∧ ∃ X, (∀ u ∈ X, ∃ q ∈ Q, ∃ x w rows, Got o (upP P (v0 q.1).par) (v0 q.1).d (v0 q.1).m vs (us q) R x w rows ∧ u = (q.1, .v x, .v [] { w with hist := rows })) ∧
    ∀ (hon : Hon W4) ks, hon.Ok a F → (NC o.H (zero o) C → Fresh ch) → EndJ net chid a Row C F X ch hon ks Kp fun c => lanesQuad pk c.1 c.2
theorem whole_CJ {vs as β} {Q : List (Nat × Pack W4 × β)} (us : Nat × Pack W4 × β → List (Step W4)) (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ y, (r.length, p, y) ∈ Q) (hB : Tg B) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par
    NC o.H (zero o) D → (∀ q ∈ Q, let t := q.1; Ctx o (Pt t) (v0 t).d (v0 t).m dp D vs as ∧ (∀ y ∈ q.2.1, Can o (Pt t) as y.2.2) ∧ OwedJ Row o (Pt t) a (v0 t).d (v0 t).m dp B D vs as (us q) q.2.1) →
    ∃ R0, ∀ R ≥ R0, ∀ k, NodeO o P (({ v0 0 with R := R } : Dial).h P) (famQ net chid pk Kp a k).sch Ln ch s → EndCJ net chid pk Kp P a v0 Row ch s B D vs Q us R k := by
  intro o Pt nc g
  let l := Q.flatMap fun q => q.2.1.flatMap fun y => (range y.1.As.length).map (q, y, ·)
  obtain ⟨R0, h⟩ := all_ge (p := fun y R => HeldV o (Pt y.1.1) (v0 y.1.1).d (v0 y.1.1).m vs (quorum (v0 y.1.1).r a) (us y.1) R (y.2.1.1.vpub o (Pt y.1.1) y.2.1.2.2 y.2.2)) l
    (forall_mem_flatMap.2 fun q m => forall_mem_flatMap.2 fun y p => forall_mem_map.2 fun j n => have ⟨g1, g3, g2, g4, g5⟩ := g q m
      held_loose (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_ends _ _ _ _) nc g1 g2 g4 (g3 y p) (g5 y p j (mem_range.1 n)).1)
  refine ⟨R0, fun R i k n => ⟨n.split.1, ?_⟩⟩
  let F := famQ net chid pk Kp a k
  obtain ⟨X, p, b⟩ := gather (g := fun (u : Nat × Fact W4 × ChainCircuits.Wit W4) => (((∃ v, u.2.1 = .v v) ∧ (ChainCircuits.R o (F.at' u.1) (upH _ (F.h u.1)) box u.2.1 u.2.2).isSome) ∧ ∀ c ∈ cu2 F u, WfQuad c.1 c.2) ∧
      ∃ q ∈ Q, ∃ x w rows, Got o (Pt q.1) (v0 q.1).d (v0 q.1).m vs (us q) R x w rows ∧ u = (q.1, .v x, .v [] { w with hist := rows }))
    (p := fun (y : (Nat × Pack W4 × β) × (Body W4 × _ × W4) × Nat) X => Lifted o (F.at' y.1.1) (B ++ D.filter (ledgerTag ·.1)) (fun z => ∃ v, (y.1.1, v) ∈ X ∧ v.1.item o = z.1) y.2.1.1 y.2.1.2.2 y.2.2)
    (fun _ _ _ s ⟨b, ls, p1, p2, p3, v, p4, p5⟩ => ⟨b, ls, p1, p2, p3, v, s p4, p5⟩) l
    (forall_mem_flatMap.2 fun q m => forall_mem_flatMap.2 fun y p => forall_mem_map.2 fun j n => by
      obtain ⟨g1, g3, g2, g4, g5⟩ := g q m
      obtain ⟨b, w, ls, rows, z1, z2, z3, z4⟩ := h _ (mem_flatMap.2 ⟨q, m, mem_flatMap.2 ⟨y, p, mem_map_of_mem n⟩⟩) R i
      have z5 := (R_up _ _ _ _ _ (d' := (v0 0).d) (m' := (v0 0).m) (R' := R)).trans z4
      have tr : AllTrue F (fun _ => True) [.inl (q.1, .inr (_, _))] := fun _ _ j => by cases mem_singleton.1 j; exact forall_mem_singleton.2 ⟨[], z5, nofun⟩
      refine ⟨[(q.1, _, .v [] { w with hist := rows })], forall_mem_singleton.2 ⟨⟨⟨⟨_, rfl⟩, Option.isSome_of_eq_some z5⟩, rowsWf k tr _ (.head _)⟩, q, m, _, _, _, z3, rfl⟩,
        b, ls, z2, fun c e => mem_append_right _ (mem_filter.2 ⟨?_, ?_⟩), mem_append_right _ (mem_filter.2 ⟨g4 _ z3.1 (.head _), (by decide : decide (ledgerTag DomainTagNumber.it) = true)⟩), _, .head _, rfl⟩
      · obtain ⟨x, e1, e2⟩ := mem_flatMap.1 e; exact g2.1 (mem_flatMap.2 ⟨x, z1 e1, e2⟩)
      · obtain ⟨x, e1, e2⟩ := mem_flatMap.1 e; exact decide_eq_true (tgCl (a := a) k (.inr x) c (mem_flatMap.2 ⟨x, .head _, e2⟩)))
  exact ⟨X, fun u m => (p u m).2, fun _ _ ho f => whole_J k.base.1 (Safe.readsQuad ..) (scQuad k) (Tg_app.2 ⟨hB, fun _ m => of_decide_eq_true (mem_filter.1 m).2⟩) (filesQuad k n) (fun x m => (p x m).1.2) n (fun x m => (p x m).1.1)
    (fun z r j y m w u => let ⟨p, i, m⟩ := mem_flatten.1 m; let ⟨_, i⟩ := cv z r j p i; ⟨((g _ i).2.2.2.2 y m w u).2, b (_, y, w) (mem_flatMap.2 ⟨_, i, mem_flatMap.2 ⟨y, m, mem_map_of_mem (mem_range.2 u)⟩⟩)⟩) f ho⟩
theorem node_J (k : DialOk P v0) (hB : Tg B) (ha : a ≤ 6) {cv re L Lb xs sg lk cid cut s} {rr : Nat → W4 → W4 → Bool} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (Row : W4 → W4 × W4 → Prop)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q)) (h : AcceptedU (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Lb cid cut g Vf xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt (xs.map (·.2.2)) ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2); let ev := fun q : Nat × Pack W4 × Bytes => (cut q.2.1.length q.2.2).2
    (∀ t, 16 < (g t).n) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) → (∀ t f u al, rr t f u = true → Row f (u, al)) →
    (∀ q ∈ Q, let z := digest o (g q.1) true (anc o q.2.1) [[(trE o (wsU o (cid q.1) (stmU o (Pt q.1) cut q.2))).1]] (ev q); Vf q.1 (g q.1).top ((g q.1).rk + 2) z (ev q) → let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H sg lk (rr t) a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ (∀ s ∈ st q, s.hu) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ ownU o (Pt t) (cid t) cut q.2 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    LaneRun o P Lb (xs.map (·.2.1)) ch s.2 ∧ ((∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) [[(trE o (wsU o (cid q.1) (stmU o (Pt q.1) cut q.2))).1]] (ev q)) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndCJ net chid pk Kp P a v0 Row ch s.1 B D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩) := by
  intro o Pt Q vs as st ev hn nc z f hr e
  obtain ⟨h, ln, c⟩ := h.split
  refine ⟨ln, Classical.or_iff_not_imp_left.2 fun n => ?_⟩
  obtain ⟨R0, y⟩ := whole_CJ (P := P) (a := a) (v0 := v0) (s := s.1) (Ln := lane_) (dp := dp) (vs := vs) (as := as) (Q := Q) (Row := Row) (fun q => (st q).flatMap (·.base)) (cover h) hB nc fun q m => by
    have x := node_ctx h.toNode q.1; have f := f q.1
    obtain ⟨l, r', i, j⟩ := stamps_mem m
    refine ⟨⟨(k.each _).1, x.1, f.1, f.2.1, z, f.2.2.1, f.2.2.2, k.base.2⟩, fun b p => x.2 l r' i b (mem_flatten.2 ⟨_, j, p⟩), ?_⟩
    obtain ⟨c1, c⟩ := Bool.and_eq_true_iff.1 (c q m); replace c1 := fun y p => eq_of_beq (all_eq_true.1 c1 y p)
    obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m (Bool.and_eq_true_iff.1 c).2
    have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := hn q.1; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, (ti q).lost (tk _) (hn _) z⟩
    simp only [ownU, cons_append, cons_subset, append_subset] at e6
    obtain ⟨o1, ⟨⟨⟨o2, o3⟩, o4⟩, o5⟩, o6⟩ := e6
    obtain ⟨t1, t2, t3⟩ := soundU (opsQuad_num _ _ _ _) (k.each q.1).1 ha nc d.1 (fun s i => ⟨fun _ z => o6 (mem_flatMap.2 ⟨s, i, z⟩), e4 s i⟩) o1 (by have := d.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, re.de] at this)
    have bl := fun l (i : l ∈ wsU o (cid q.1) (stmU o (Pt q.1) cut q.2)) w j => (full_op l (fun _ z => o3 (mem_flatMap.2 ⟨l, i, z⟩)) w j).trans
      ((parts_op _ (by rw [flatten_cons, flatten_nil, append_nil]; exact mem_map_of_mem i)).trans .refl o2) (Subset.refl _)
    refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; o6 (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩), fun y p j lt => ?_⟩
    obtain ⟨i, w⟩ := getElem?_of_mem p
    have mb : buOf o (Pt q.1) y.1 y.2.2 _ ∈ stmU o (Pt q.1) cut q.2 := mem_map.2 ⟨(y, i), mem_zipIdx_iff_getElem?.2 w, rfl⟩
    have mc : _ ∈ (buOf o (Pt q.1) y.1 y.2.2 ((cut q.2.1.length q.2.2).1.getD i (zero o))).cs := mem_map_of_mem (mem_range.2 lt)
    have b1 := fun w i => bl _ (mem_flatMap.2 ⟨_, mb, .head _⟩) w (mem_flatMap.2 ⟨_, mc, i⟩)
    have cs := fun w i => o4 (a := w) (mem_flatMap.2 ⟨_, mb, i⟩)
    refine ⟨?_, juJ (opsQuad_num _ _ _ _) nc (hr q.1) (cs _ (.head _)) (t3 _ _ (cs _ (.tail _ (.head _))) (bl _ (mem_flatMap.2 ⟨_, mb, .tail _ (.head _)⟩) _ (.head _)))
      (t2 _ _ (cs _ (.tail _ (.tail _ (mem_map.2 ⟨_, mc, rfl⟩)))) (b1 _ (.tail _ (.head _))))⟩
    have b2 := b1 _ (.head _); rw [c1 y p] at b2 ⊢
    refine t1 y.1 j (o5 (mem_map.2 ⟨.v _, mem_flatMap.2 ⟨y, p, mem_flatMap.2 ⟨j, mem_range.2 lt, ?_⟩⟩, rfl⟩)) b2
    rw [(k.each q.1).1.on, c1 y p]; exact .head _
  exact ⟨R0, fun R i => y R i _ (node_R h.toNode R)⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
namespace CompiledCircuits.PaymentCircuits
variable [S : Shp]
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.Cfg CompiledCircuits.BlakeRowVerifier
open TowerProofs.SqueezeOracle (okD)
set_option autoImplicit false
/-- TreeR less the log of the rows' slice -/
def TreeJ (c : CompiledCircuits.Cfg) (z : Fs) (l : List (ℕ × Asg)) (G : Lg) (y : Leaf.Dg) : Prop := (∀ x ∈ l, (x.1 ∈ ids ∧ Real z.k z.b x.1 x.2) ∧ (x.1 = 1 ∨ x.1 = 5 → Logs G x.2)) ∧ Links (l.map (ob c z.b z.d.f true)) ∧ ∃ w, (65, w) ∈ l ∧ y = Leaf.d4 w 169
theorem TreeJ.logs {c z l G y} (t : TreeJ c z l G y) : TreeR c z l G (logR (l.flatMap fun x => ptsW (cap x.1) x.2)) y := ⟨fun x m => ⟨(t.1 x m).1, (t.1 x m).2, fun _ => gate_hy fun _ q => mem_flatMap.2 ⟨x, m, q⟩⟩, t.2⟩
/-- On a log G where AllK holds (its bound: EndUReg), tables tb are decoded. If THE row node accepts raw blocks and each stamp has TreeJ at the node's digest and Svc for each hv, then every record is an accepted line on the tables' REAL calls, and Fresh, LaneSafe, EndCJ, or a break. No GoodX. -/
def EufUReg {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (Z : ℕ → Fs) (ct : ℕ → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (g : ℕ → Rgy) (br : ℕ → Branch W4) : Prop :=
    let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12
    ∀ G : Lg, AllK c.chid G → ∃ tb : ℕ → ℕ → Asg → ℕ → ℕ → UInt64,
    ∀ ln v0 sub must, let n := cfBr (primL ln v0) sub must fun t => (cs (t - 1)).branch
    ∀ L cut Vf xs ch s, AcceptedUR I.o c.P (H0 cs) (schC cs) L (laneNet (primL ln v0) I.o n) (fun _ => cidH) cut g Vf br xs ch s → ∀ (Ds : Cs W4) (X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let Q := stamps F.at' (xs.map (·.2.2)) ch; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let W := fun q : ℕ × Pack W4 × LedgerRules.Bytes => rdL (Z q.1) (ct q.1) (X q); let ob := fun q => PaymentCircuits.pool (cs q.1) (Z q.1) I (W q); let sp := fun q => (ob q).flatMap (·.2.2); let rc := Q.flatMap fun q => rcs (Z q.1) (W q)
    let ev := fun q : ℕ × Pack W4 × LedgerRules.Bytes => (cut q.2.1.length q.2.2).2; let ws := fun q : ℕ × Pack W4 × LedgerRules.Bytes => [[(trE I.o (wsU I.o cidH (stmU I.o (F.at' q.1) cut q.2))).1]]
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun q => LedgerRules.RecursiveRows.RecursiveSoundness.ownU I.o (F.at' q.1) cidH cut q.2 ++ (sp q).flatMap (·.calls I.o c.d 1)) ++
        (Q.flatMap (fun q => cal (cs q.1) (Z q.1) I (tb q.1) (W q)) ++ Ds)); let E := CachedHistory.rt I.x.o (cE c 9) D
    (∀ a ∈ Ds, domD a) → (∀ q ∈ Q, TreeJ (cs q.1) (Z q.1) (X q) G (digest I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) ∧ ∀ w, (3, w) ∈ W q → Svc (cs q.1) (Z q.1).e I E w) →
    (∀ q ∈ Q, PaymentCircuits.Dec (cs q.1) (Z q.1) (tb q.1) (W q) G) ∧ (∀ q ∈ Q, ∀ x ∈ rcs (Z q.1) (W q), rrU (pinU cidH) c.nt c.chid 332 (phiU cidH) 15 (logR ((X q).flatMap fun x => ptsW (cap x.1) x.2)) ∅ x.1 x.2 = true) ∧
    ∀ Sh Bx, Sm Bx → let lz := (xs.map (·.2.1)).map fun x => (cutG x).1; let BL := laneB I.o n Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) ((Fresh ch ∧ LaneSafe I.o c.P n (n.lim BL) Sh lz ch s.2.1) ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      ((KeyHit I E ∨ ∃ q ∈ Q, LostC (cs q.1) (Z q.1) (W q)) ∨ (∃ q ∈ Q, LostP c.nt c.chid ((g q.1).n, hdr I.o (g q.1) true (anc I.o q.2.1) (ws q) (ev q)) (ob q)) ∨ ∀ B, Tg B → ∃ R0, ∀ R ≥ R0,
        EndCJ c.nt c.chid c.chid QuadByteHash.p12 c.P c.d (cs · |>.dial) (fun f y => (f, y.1) ∈ rc) ch s.1 B D vs Q (fun q => (sp q).flatMap (·.base)) R ⟨(dials h).base, (dials h).each⟩))
set_option maxHeartbeats 800000 in
open Classical in
attribute [local irreducible] rowU pinU phiU BlakeRowVerifier.Par.lay LostP LostC GoodFrame TwoLoose kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk blkW kept TreeR rdL PaymentCircuits.Tree PaymentCircuits.Dec cal Svc recs Links PaymentCircuits.pool AllK digest hdr FrameRows.trap RecU TowerProofs.SqueezeOracle.Good cidH oneOk okD EndJ TreeJ logR rrU
  TowerProofs.SlotPrograms.Prog.checkB LedgerRules.RecursiveRows.RecursiveSoundness.ownU TowerProofs.SlotPrograms.lane Rows LogsR CachedHistory.rt cE KeyHit OrBreak in
theorem recU_euf {cs : ℕ → CompiledCircuits.Cfg} (h : ∀ t, (cs 0).next (cs t) = true) {Z : ℕ → Fs} {ct : ℕ → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct} {g : ℕ → Rgy} {br} (k : ∀ t, (br t).cc = false ∧ (br t).par = (fam h QuadByteHash.p12).at' t) (o : ∀ t, rowU (cs t) (Z t) (ct t) (g t) = true) (rm : ∀ t u, (cs u).dial.p.room ≤ wideQuad (cs 0).P false (cs t).dQuad) : EufUReg h Z ct g br := by
  unfold EufUReg; intro I c F
  have r := fun t => (Bool.and_eq_true_iff.1 (rowU_ok (o t)).1).1; have r' := fun t => (rowU_ok (o t)).2
  have d : ∀ t, (cs t).d = c.d := fun t => by have := h t; simp only [Cfg.next, Bool.and_eq_true, decide_eq_true_eq, cons.injEq] at this; exact this.2.2.2.2.2.2.2.2.1
  have n := fun t => (next_el h t).2.2; have p : ∀ t, (cs t).P = F.at' t := fun t => (n t).1.symm
  intro G ak
  choose tb gd using fun t => goodU (r t) (next_el h t).2.1 (G := G) (by rw [show (cs t).chid = _ from (n t).2.2.2.2.1]; exact ak)
  refine ⟨tb, fun ln v0 sub must L cut Vf xs ch s ac Ds X => ?_⟩
  intro Q vs as W ob sp rc ev ws D E wd e; replace ac := ac.u k
  have ac' := AcceptedU.split (F := F) ac; have nd := ac'.1.toNode; have tr := fun q u => ((e q u).1.logs.tree (rowU_ok (o _)).1).2; replace gd := fun q u => gd _ _ _ _ (tr q u)
  have t2 : ∀ {l : Cs W4}, T2 l → ∀ c ∈ l, domD c := fun u c m => .inl (by have := u c m; omega)
  refine ⟨fun q u => (gd q u).1.1, fun q u => forall_mem_flatMap.2 fun x m => forall_mem_map.2 fun z v => (by
    have t := tr q u; unfold PaymentCircuits.Tree at t; obtain ⟨m, i⟩ := mem_filter.1 m; replace i := of_decide_eq_true i; have t := t.1 x m
    rw [← (n q.1).2.2.2.1, ← (n q.1).2.2.2.2.1]; exact rows_rr (I := (cs q.1).instQ (next_el h q.1).2.1 (cs q.1).chid QuadByteHash.p12) rfl logR_gr i ((parts (r q.1)).2.2 _ t.1.1) t.1.2 (t.2.2 i) z v), fun Sh Bx sx => (span_lane h br_ok (net_run _ _ _ ac'.2.1) Sh Bx sx).imp fun v => ⟨v, brkD (dom_all (k := dials h) nd (Q := ([] : List Empty)) (e := nofun) (Pt := nofun) (p := nofun) (st := nofun)
    (forall_mem_append.2 ⟨forall_mem_flatMap.2 fun _ _ => t2 (forall_mem_append.2 ⟨ownU_t2 _ _ _ _ _, forall_mem_flatMap.2 fun s _ => st_t2 s⟩), forall_mem_append.2 ⟨forall_mem_flatMap.2 fun q u a v => ?_,
      wd⟩⟩)) fun nc => Classical.or_iff_not_imp_left.2 fun bad => Classical.or_iff_not_imp_left.2 fun nl B tg => ?_⟩⟩
  · have := (gd q u).1.2.1; rw [(inst_eq h _).1] at this; exact (this a v).elim (fun _ => .inl (by omega)) fun w => (w a (.head _)).imp_left (by omega)
  have s1 : ∀ t, ancsC I.o (F.at' t) as ⊆ D ∧ filesCQuad I.o false (setOf (F.at' t) false vs) ((F.at' t).x vs.length) ⊆ D := fun _ => append_subset.1 fun _ u => mem_append_left _ (mem_append_right _ u)
  have s0 : ∀ j < 3 + 5, ca (emp I.o j) (emp I.o j) ∈ D := fun j u => mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_range.2 u)))
  have cm := fun t => p t ▸ (parts (r t)).1.2.2.1; have wd := fun t => fitD (k := dials h) nd (rm t)
  refine ((node_J (sg := fun _ _ => false) (lk := fun _ _ => true) (cv := I.cv) (re := I.real) (rr := fun _ l u => (l, u) ∈ rc) (dials h) tg (parts (r 0)).1.2.1 ob _ (fun t => (r' t).2.1) (fun q => ?_) ac (fun t => by rw [(cons.inj (r' t).1).1]; exact S.ok.1.2) nc s0
    (fun t => ⟨(s1 t).1, (s1 t).2, wd t, cm t⟩) (fun _ _ _ _ m => of_decide_eq_true m) fun q u _ => ?_).2.resolve_left nl)
  · rw [← (n q.1).2.2.2.1, ← (n q.1).2.2.2.2.1]; unfold ob PaymentCircuits.pool; exact tied
  have j := (gd q u).2; rw [(inst_eq h _).1, (inst_eq h _).2, p, d] at j
  clear gd
  obtain ⟨j1, j2, j3, j4, j5⟩ := (j D vs as (fun _ _ => false) (fun l u => (l, u) ∈ rc) nc (nc_x (nc.mono rt_sub) fun v => bad (.inl v)) (fun _ v => mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨q, u, v⟩))))
    ⟨F.ok _, (node_ctx (k := dials h) nd q.1).1, (s1 _).1, (s1 _).2, s0, wd _, cm _, (dials h).base.2⟩ (e q u).2
    fun x a i z v => decide_eq_true (mem_flatMap.2 ⟨q, u, mem_flatMap.2 ⟨x, mem_filter.2 ⟨a, decide_eq_true i⟩, mem_map_of_mem v⟩⟩)).resolve_left fun v => bad (.inr ⟨q, u, v⟩)
  exact ⟨(r' q.1).2.1 ▸ j1, j2, j3, j4, j5, fun _ v => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨q, u, v⟩))⟩
#print axioms recU_euf
end CompiledCircuits.PaymentCircuits
namespace CompiledCircuits.Cfg
attribute [local irreducible] PaymentCircuits.EufUReg uRows PaymentCircuits.rowU in
/-- END on the table -/
theorem uRows_euf {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l ex m cap cbLn L z ct} (o : uRows b l ex m cap cbLn L z ct = true) : let p := fun t => (rw b l (idx l t)).pin
    ∃ k : tabOk b l = true, PaymentCircuits.EufUReg (tab_el k) (z ∘ p) (ct ∘ p) (rgU ∘ p) (brAt b l ex) :=
  have ⟨_, k, _, y, u, v, _⟩ := uRows_ok o; ⟨k, PaymentCircuits.recU_euf _ (fun t => ⟨(y t).2.2.1.2.1, (y t).2.1⟩) u v⟩
#print axioms uRows_euf
end CompiledCircuits.Cfg
