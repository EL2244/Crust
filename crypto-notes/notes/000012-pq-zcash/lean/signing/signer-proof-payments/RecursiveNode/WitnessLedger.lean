import RecursiveNode.SpreadQuorumSound
import LedgerRules.LiftingBackEnds
/-! ON WITNESSES: each cell opens on the whole range and on a policy word that is Met on the label f of its bundle => the ledger on words, or a break of the file hash or of BLAKE3. Row f a: a record on the label f has the ask a. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {net : UInt64} {chid : W4} (o : Ops W4) (P : Par) {Hs : Hist} (d : Nat) (Row : W4 → W4 × W4 → Prop) (B : List (Call W4))
def tkC (a : W4 × W4) : Call W4 := (201, [a.1, a.2])
/-- the label of a bundle: itemS of cell 0 -/
def labU (b : Hd W4) : W4 := itemS (val o) (b.spub o P 0)
def OpU (f k : W4) : Prop := ∃ a, Row f a ∧ tkC a ∈ B ∧ o.H 201 (tkC a).2 = k
def MetB (D : List (Call W4)) (f au : W4) : Prop := ∀ p : Quo W4, polQ o d 1 p ⊆ D → p.au o d = au → MetE p (OpU o Row B f)
def CelU (b : Hd W4) (k : Nat) : Prop := let c := UInt64.ofNat b.As.length; ∃ au z r bl, bl.length = P.C ∧ oaC o P au z r bl 0 c ⊆ B ∧ (b.spub o P k).A = openA (val o) P au z r bl 0 c ∧
  ∀ D, B ⊆ D → NC o.H (zero o) D → MetB o d Row B D (labU o P b) au
variable {o P} (F : Fam o P Hs) (X : List (Nat × Fact W4 × Wit W4)) (ch : List (Blk W4 × List (Mt W4))) (h : Hon W4) (as : List (W4 × W4))
def cu1 (x : Nat × Fact W4 × Wit W4) : List (Call W4) := laneC (F.N x.1).sc.core x.2
def cu2 (x : Nat × Fact W4 × Wit W4) : List (Call W4) := slotC (F.N x.1).sc x.2
/-- the back end's duty -/
def BuiltU : Prop := ∀ l s, l :: s <:+ ch → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let t := s.length
  CelU o (F.at' t) d Row B y.1.toHd k ∧ Lifted o (F.at' t) B (fun z => ∃ v, (t, v) ∈ X ∧ v.1.item o = z.1) y.1 y.2.2 k
variable (o P Hs) in
/-- No event on words; under each shown nullifier max(1, t) places have a record on the label of THIS body whose ask opens the member's tk (it IS the member's ask, if listed), from a run of that device that agrees and lists the note,
    or on a label that the device never signed (lost key, or a win of EUF); a cell word that an honest run rebuilt is mined only beside such records -/
def Hon.SafeU (J : Nat) : Prop := Words o P Hs (fun _ => True) J ch (h.notes.map (·.1)) (h.runs.map (·.2)) ∧
  (∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → let f := labU o P b.toHd
    MetE x.2 fun k => (∃ a, Row f a ∧ o.H 201 (tkC a).2 = k ∧ ∀ a' ∈ as, o.H 201 (tkC a').2 = k → a' = a) ∧
      ((∃ r ∈ h.runs, r.1.2 = k ∧ r.2.1 = x.1.1.au ∧ Agree o P b r.2.2 ∧ x.1.2 ∈ r.2.2.acts true) ∨ ∀ r ∈ h.runs, r.1.2 = k → r.2.2.tau = none → itemS (val o) (cellQ o P r.2.2) ≠ f)) ∧
  ∀ r ∈ h.runs, ∀ p : Quo W4, polQ o d 1 p ⊆ B → p.au o d = r.2.2.tau.getD r.2.1 → ∀ l ∈ ch, ∀ y ∈ l.1.flatten, ∀ x ∈ cov o P r.2.2, x.A ∈ y.1.As → MetE p (OpU o Row B (labU o P y.1.toHd))
variable (o P) in
/-- what stands for a signature: cell 0 of a mined body, Met on its item -/
def SwU (D : List (Call W4)) (au : W4) (z : SPub W4 U) : Prop := (∃ b ∈ bodies (ch.map (·.1)), z = b.spub o P 0) ∧ factC o (.s z) ⊆ D ∧ MetB o d Row B D (itemS (val o) z) au
variable {β : Type} (G : β → W4) (enc : Call W4 → β) (net chid)
/-- the V units witness the chain (WitClean: the ledger laws) and SafeU holds, or the finder, on clear calls and at most two units, breaks G (history) or BLAKE3 -/
def EndU : Prop := let J := P.x ch.length + 2
  let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ (h.calls d F J ++ (as.map tkC ++ h.runs.flatMap (fun r => factC o (.s (cellQ o P r.2.2))) ++
    (bodies (ch.map (·.1))).map fun b => (DomainTagNumber.msg, [b.m o P, (val o).n2 0 (.ofNat b.As.length)])))); let D := C ++ X.flatMap (cu1 F)
  OrBreak G enc o.H (zero o) (clear2 F ch) X (cu2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cu1 F)
    (WitClean F.boxed (ViaE o P (SwU o P d Row B ch D) D) ch D (clear2 F ch ++ X.flatMap (cu2 F)) ∧ h.SafeU o P Hs d Row B ch as J))
variable {d Row B F X ch as G enc net chid}
omit h
/-- THE WHOLE STATEMENT, at the node; any schedule -/
theorem whole_U {dom Ln s hon} (hP : P.Ok) (ro : Reads o net chid G enc dom) (tg : ∀ t, (F.N t).sc.core.Tg) (hB : Tg B) (d1 : ∀ a ∈ clear2 F ch, dom a) (d2 : ∀ x ∈ X, ∀ a ∈ cu2 F x, dom a) (h : NodeO o P Hs F.sch Ln ch s)
    (tr : ∀ x ∈ X, (∃ v, x.2.1 = .v v) ∧ (R o (F.at' x.1) (upH Hs (F.h x.1)) box x.2.1 x.2.2).isSome) (bt : BuiltU d Row B F X ch) (fr : NC o.H (zero o) B → Fresh ch) (ho : hon.Ok d F) : EndU net chid d Row B F X ch hon as G enc := by
  unfold EndU; intro J; dsimp only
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
    show ∃ w, True1 _ _ _ _ (ViaE o P (SwU o P d Row B ch (clear1 F ch ++ C ++ X.flatMap (cu1 F))) (clear1 F ch ++ C ++ X.flatMap (cu1 F))) _ ∧ _ ⊆ clear1 F ch ++ C ++ X.flatMap (cu1 F) ∧ _; rw [eD]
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
      have b2 := b2.trans sC.1.2; simp only [oaC, rkC, cons_subset] at b2; simp [Hd.short] at sh
      have cs : callsS o (F.at' s.length) (y.1.spub o (F.at' s.length) k) ⟨au, alOf o _ z 0 (.ofNat y.1.As.length), r, bl, 0, .ofNat y.1.As.length, []⟩ ⊆ D :=
        append_subset.2 ⟨cons_subset.2 ⟨b2.2.2.1, cons_subset.2 ⟨b2.2.1, cons_subset.2 ⟨sC.2.2.2 (mem_map_of_mem mb), nil_subset _⟩⟩⟩, b2.2.2.2⟩
      refine ⟨.s ⟨au, alOf o (F.at' s.length) z 0 (.ofNat y.1.As.length), r, bl, 0, .ofNat y.1.As.length, []⟩, ⟨R_box b1 rfl ⟨b3, ⟨UInt64.zero_le, ?_⟩, rfl⟩, ?_⟩, cs, nil_subset _⟩
      · show UInt64.ofNat k < UInt64.ofNat _; rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega
      rintro _ _ ⟨⟩ ⟨⟩
      refine ViaE.up c ((ViaE.of c' cs).2 ⟨y.1.spub o P 0, rfl, ⟨⟨_, mb, rfl⟩, fun _ z => sC.1.1 (stmtC_sub e (mem_append_left _ (mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨_,
        mem_flatMap.2 ⟨y, mq, mem_flatMap.2 ⟨0, mem_range.2 (by omega), mem_append_right _ (by rw [c'.ok.on]; exact .head _)⟩⟩, z⟩⟩⟩))), b4 D sC.1.2 nc⟩, fun q ⟨⟨_, _, dv⟩, ne⟩ x => ?_⟩)
      have := c'.dev_open dv (length_pos_iff.2 ne) (a2.trans sC.1.2) a1 ((congrArg (·.A) x).trans a3)
      show msgOf (val o) _ (y.1.spub o P 0).m 0 _ = _
      rw [SReq.msg, ← x, ← this.1, ← this.2]; rfl
  obtain ⟨_, w⟩ := w
  change WitS _ (ViaE o P (SwU o P d Row B ch (clear1 F ch ++ C ++ X.flatMap (cu1 F))) (clear1 F ch ++ C ++ X.flatMap (cu1 F))) (clear1 F ch ++ C ++ X.flatMap (cu1 F)) _ at w; rw [eD] at w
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
    refine (s _ (n x m).2 (ho.1 x m).2).imp fun _ ⟨a, r, i, j⟩ => ⟨⟨a, r, j, fun a' ma ea => ?_⟩, Classical.or_iff_not_imp_left.2 fun no z mz kz tz ez => no ⟨z, mz, kz, q _ (mem_map_of_mem mz) tz ?_⟩⟩
    · have := c.two (sC.2.2.1.1 (mem_map_of_mem ma)) (sC.1.2 i) (ea.trans j.symm); exact Prod.ext this.1 this.2
    · have g := (c.nc.args (sC.2.2.1.2 (mem_flatMap.2 ⟨z, mz, .head _⟩)) (f (.head _)) ez).2
      simp only [cons.injEq, and_true] at g; have := c.num.n g.2.2.1
      generalize cellQ .. = y, b.spub o P 0 = y' at g this; cases y; cases y'; simp_all
  · obtain ⟨u, s, rfl⟩ := append_of_mem ml; obtain ⟨⟨⟨_, dv⟩, _⟩, _⟩ := lg z mz; have c' := cx (F := F) c s.length
    obtain ⟨k, lt, ek⟩ := mem_iff_getElem.1 m
    obtain ⟨au, _, _, _, b1, b2, b3, b4⟩ := (bt l s (suffix_append ..) y my k lt).1
    obtain ⟨⟨lk, q1, q2, q3, _⟩, q4, -⟩ := (c'.dev c (e ▸ dv)).cell i _ (getElem?_eq_getElem (mem_range.1 li))
    simp only [Hd.spub, getD_eq_getElem?_getD, q1, getElem?_eq_getElem lt, Option.getD_some] at ek b3
    exact b4 D sC.1.2 c.nc p (pc.trans sC.1.2) (c'.oa (b2.trans sC.1.2) q4 (q3 ▸ q2.1 (.tail _ (.head _))) b1 (b3.symm.trans (ek.trans (by rw [← q3]; rfl)))).1.symm
end LedgerRules.Safe
#print axioms LedgerRules.Safe.whole_U
