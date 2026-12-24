import LedgerRules.MergingBlake2bWrap
import LedgerRules.MergingNodeLane
import LedgerRules.ChildStepFree
/-! imageU_all, imageG_all with the tower named. -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace TowerProofs.ByteImages.MergeTowerImage.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier BlakeCipher BlakeCompression Leaf LedgerRules.Chain
open Rows (D In Out)
variable (I : Im) {σ τ ρ : Type} (a : Ad σ) (f : ℕ → AdF) {aL : ℕ → AdL τ ρ}
/-- the tower that the tests ok and okG examine: a function of the image and the tested advice (j is a proof) -/
def tow (j : I.Inj I.fds) : TU := (I.tu a (I.tl a f I.fds j) (mks a (I.tl a f I.fds j))).norm
/-- all data of the wraps under G -/
def Wraps {t : TU} (pin : D) (w : t.Gw) : Prop := w.1 = I.n - I.r ∧ ∀ i, (w.2 i).1 = I.r + 1 + i ∧ w.3 i = pin ∧ w.4 i = i ∧ w.5 i = 4
variable {I a f}
attribute [local irreducible] okN pg renOk hash fds lfOf TU.parts TL.parts rngs fmt cv KeccakPrograms.ByteWires.parse vk0 in
theorem ok_named {pin} (o : I.ok a f aL pin = true) : hash I.m = pin ∧ ∃ j, I.Sound f (I.tow a f j) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at o; obtain ⟨⟨⟨o0, hd⟩, -⟩, o⟩ := o; split at o; swap; cases o
  next h =>
  refine ⟨o0, h, ?_⟩; unfold tow
  simp only [parts, tasks_iff, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, true_implies] at o
  obtain ⟨⟨o4, o5⟩, o1, o2⟩ := o
  have hd : hw I.m 15 = 2 ∧ 0 < I.r := by simp only [hdOk, Bool.and_eq_true, decide_eq_true_eq] at hd; omega
  generalize e : I.tl a f I.fds h = l at *; generalize mks a l = M at *
  have t := TU.parts_ok (TL.ok_of o1) o2
  have n : l.n = I.n := by rw [← e]; rfl
  have bat : ∀ x, (I.tu a l M).norm.bat x = decide (x.1 = 0) := by subst e; exact fun _ => rfl
  have lf : ∀ j < 2, (I.tu a l M).norm.lf j = (I.lf f j).norm := by subst e; exact fun | 0, _ | 1, _ => rfl
  have v : I.tv = (I.tu a l M).norm.tv := by
    rw [I.tv_eq l.toNt]; subst e; funext i y; rw [Nt.tv, Nt.tab, Nt.tv, Nt.tab]; split; rfl
    show tabO (I.T.getD (i - 11) ListProofImage.e0) _ = tabO { (I.T.mapIdx fun i => ren a.VT (a.ν i)).getD (i - 11) ListProofImage.e0 with view := a.VT } _
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
    cases e : I.T[i - 11]? with
    | none => simp [tabO, tabP, ListProofImage.e0]
    | some P => exact (tab_ren _ _ _ (Array.all_eq_true_iff_forall_mem.1 o4 (P, _) (Array.mem_zipIdx_iff_getElem?.2 e)) _).symm
  have run : ∀ k S p B, (I.run k S p).Runs B true → 0 < k → ∃ x : Fin ((I.tu a l M).norm.n + 1), x.1 = k ∧ ¬ (I.tu a l M).norm.bat x ∧ (((I.tu a l M).norm.f x).gg = I.gg x ∧
      (I.r < x → (I.tu a l M).norm.rk ((I.tu a l M).norm.ch x) = r32 (I.rc I.r) 0)) ∧ (S.length = 2 * 2 ^ I.gg k → (I.tu a l M).norm.PassN x B S) := fun k S p B r k0 => by
    unfold Im.run at r; split at r; swap; cases r
    next R q =>
    have := (Array.getElem?_eq_some_iff.1 q).1
    obtain ⟨x, rfl⟩ : ∃ x : Fin ((I.tu a l M).norm.n + 1), x.1 = k := ⟨⟨k, by show k < l.n + 1; unfold Im.n at n; omega⟩, rfl⟩
    have b : ¬ (I.tu a l M).norm.bat x := by rw [bat]; exact fun c => k0.ne' (of_decide_eq_true c)
    have o := o5 x; simp only [lastOk, q, Option.all_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at o
    obtain ⟨o, w⟩ := o.resolve_left (by omega); have m := (t.1.2.2.1 x b).num
    have g : (I.tu a l M).norm.OkV x := (Classical.em _).elim (t.2 x b) fun c => t.1.2.2.2 x (by simp [TU.node, b, c])
    exact ⟨x, rfl, b, o, fun s => ⟨b, _, node_acc (x := 0) (g.regd m) rfl w (by rw [s, ← o.1]; exact m.1.2.2.2.2.symm) (v ▸ r)⟩⟩
  refine ⟨t, ⟨by show I.r - 1 + 1 = _; omega, by subst e; show hw I.m 15 / 2 % 2 + 1 = 2; omega, lf, rfl⟩, fun j u b B => row_of (by rw [lf j u]; unfold Im.lf lfOf; rfl), fun k N p B r => ?_, fun L p B r => ?_⟩
  · unfold Im.node at r; split at r; swap; cases r
    obtain ⟨x, rfl, b, g, w⟩ := run _ _ _ _ r (by omega)
    have c : ¬ (I.tu a l M).norm.top x := by show ¬ decide (I.r < x.1) = true; simp; omega
    have := ((if_neg c).mp ((t.1.2.2.1 x b).good ((I.tu a l M).norm.tb ((I.tu a l M).norm.f x)))).1.num.1
    exact ⟨x, by simp [TU.node, b, c], by show x.1 - 1 + 1 = _; omega, w (by rw [← g.1, this]; rfl)⟩
  · unfold Im.wrap at r; split at r; swap; cases r
    next k q =>
    split at r; cases r
    have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some q); have q : L.length ≤ 2 ^ I.gg k := by simpa using List.find?_some q
    obtain ⟨x, rfl, b, g, w⟩ := run _ _ _ _ r (by omega)
    have s : (I.pad x L).length = 2 ^ I.gg x := by simp [pad]; omega
    have : I.stmW x L = (I.tu a l M).norm.stm (x, I.pad x L) := by
      rw [TU.stm, g.1, g.2 (by omega), ← s, stmW, wds, List.flatMap_map]; generalize I.pad x L = P
      conv => lhs; rw [show P = (List.range P.length).map (P.getD · (0, 0)) from List.ext_getElem (by simp) fun i u _ => by simp [u], List.flatMap_map]
      rfl
    exact ⟨(x, I.pad x L), List.subset_append_left .., ⟨s ▸ Nat.pow_le_pow_right two_pos (Nat.min_le_right _ 10), List.append_subset.2 ⟨.refl _, fun _ u => by cases L; contradiction; exact List.eq_of_mem_replicate u ▸ .head _⟩⟩, by show decide (I.r < x.1) = true; simp; omega, s.trans (by rw [g.1]),
      this ▸ w (by rw [this, TU.stm, wds_len, List.length_map, List.length_range, g.1])⟩
open GSeal.ImagePinning in
attribute [local irreducible] okN pg renOk hash fds lfOf TU.partsG TL.parts rngG fmt cv KeccakPrograms.ByteWires.parse vk0 fdOf checkRef cps W.pw Fmt.ref in
theorem okG_named {pin} (o : I.okG a f aL pin = true) : fdOf gB I.m = pin ∧ ∃ j w, I.Wraps pin w ∧ I.SoundG f pin (I.tow a f j) w := by
  simp only [okG, Bool.and_eq_true, decide_eq_true_eq] at o; obtain ⟨⟨⟨o0, hd⟩, -⟩, o⟩ := o; split at o; swap; cases o
  next h =>
  refine ⟨o0, h, ?_⟩; unfold tow
  simp only [partsG, tasks_iff, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, true_implies] at o
  obtain ⟨⟨o4, o5⟩, o1, o2⟩ := o
  have hd : hw I.m 15 = 2 ∧ 0 < I.r ∧ I.r < I.n ∧ I.n < 200 := by simp only [hdG, Bool.and_eq_true, decide_eq_true_eq] at hd; omega
  generalize e : I.tl a f I.fds h = l at *; generalize mks a l = M at *
  have t := TU.partsG_ok (TL.ok_of o1) o2
  have n : l.n = I.n := by rw [← e]; rfl
  have bat : ∀ x, (I.tu a l M).norm.bat x = decide (x.1 = 0) := by subst e; exact fun _ => rfl
  have lf : ∀ j < 2, (I.tu a l M).norm.lf j = (I.lf f j).norm := by subst e; exact fun | 0, _ | 1, _ => rfl
  have v : I.tv = (I.tu a l M).norm.tv := by
    rw [I.tv_eq l.toNt]; subst e; funext i y; rw [Nt.tv, Nt.tab, Nt.tv, Nt.tab]; split; rfl
    show tabO (I.T.getD (i - 11) ListProofImage.e0) _ = tabO { (I.T.mapIdx fun i => ren a.VT (a.ν i)).getD (i - 11) ListProofImage.e0 with view := a.VT } _
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
    cases e : I.T[i - 11]? with
    | none => simp [tabO, tabP, ListProofImage.e0]
    | some P => exact (tab_ren _ _ _ (Array.all_eq_true_iff_forall_mem.1 o4 (P, _) (Array.mem_zipIdx_iff_getElem?.2 e)) _).symm
  have f1 : ∀ x : Fin ((I.tu a l M).norm.n + 1), I.r < x → (I.tu a l M).norm.f x = I.fW x := fun x u => by
    have b : ¬ (I.tu a l M).norm.bat x := by rw [bat]; exact fun c => (Nat.zero_lt_of_lt u).ne' (of_decide_eq_true c)
    have g : l.f x = I.fmt x := by subst e; show Prod.snd (((Array.range (I.n + 1)).map fun x => (r32 (I.rc x) 0, I.fmt x)).getD x.1 _) = _; simp [show x.1 < I.n + 1 from x.2]
    refine (congrArg (fun k : Vk => TL.nF k.f) (if_neg b)).trans (congrArg TL.nF ?_)
    show TL.nP (l.T (l.f x).tab) (l.f x) = _
    rw [g]; subst e; show TL.nP ((I.T.mapIdx fun i => ren a.VT (a.ν i)).getD _ ListProofImage.e0) _ = _
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]; cases I.T[(I.fmt x).tab - 11]? <;> rfl
  let w : (I.tu a l M).norm.Gw := ⟨I.n - I.r, fun i => ⟨I.r + 1 + i, by show _ < l.n + 1; omega⟩, fun _ => pin, (·), fun _ => 4, fun i j _ q => Fin.ext (by omega), fun i => ⟨by rw [bat]; simp, by show decide (I.r < I.r + 1 + i) = true; simp; omega⟩⟩
  refine ⟨w, ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩, t, ⟨by show I.r - 1 + 1 = _; omega, by subst e; show hw I.m 15 / 2 % 2 + 1 = 2; omega, lf, rfl⟩, fun j u b B => row_of (by rw [lf j u]; unfold Im.lf lfOf; rfl), fun k N p B r => ?_, fun ptr pa L p B r => ?_⟩
  · unfold Im.node at r; split at r; swap; cases r
    unfold Im.run at r; split at r; swap; cases r
    next _ R q =>
    obtain ⟨x, rfl⟩ : ∃ x : Fin ((I.tu a l M).norm.n + 1), x.1 = k := ⟨⟨k, by show k < l.n + 1; omega⟩, rfl⟩
    have b : ¬ (I.tu a l M).norm.bat x := by rw [bat]; exact fun c => by have := of_decide_eq_true c; omega
    have c : ¬ (I.tu a l M).norm.top x := by show ¬ decide (I.r < x.1) = true; simp; omega
    have o := o5 x; rw [if_neg (by omega)] at o; simp only [lastOk, q, Option.all_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at o
    have d : (I.tu a l M).norm.node x := by simp [TU.node, b, c]
    have m := t.2.2.1 x b; have := ((if_neg c).mp (m.good ((I.tu a l M).norm.tb ((I.tu a l M).norm.f x)))).1.num.1
    exact ⟨x, d, by show x.1 - 1 + 1 = _; omega, b, _, node_acc (x := 0) (TU.regN t d) rfl (o.resolve_left (by omega)).2 (m.num.1.2.2.2.2.trans (by rw [this]; rfl)).symm (v ▸ r)⟩
  · unfold wrapG at r; split at r; swap; cases r
    next i q =>
    have m := List.mem_range.1 (List.mem_of_find?_eq_some q); have g : I.r < w.ix ⟨i, m⟩ := by show I.r < I.r + 1 + i; omega
    have o := o5 (w.ix ⟨i, m⟩); rw [if_pos g] at o
    exact w.chk ⟨i, m⟩ ⟨f1 _ g, of_decide_eq_true o, v⟩ (fun _ => test_ok (lift_ok _)) (gd_ok r).2
end TowerProofs.ByteImages.MergeTowerImage.Im
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.MergeTowerImage
variable {σ τ ρ : Type} {c : Cfg} {m : ByteArray} {a : Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ} {pin : Rows.D} {p p' : Prog} {L L' : Lay} {gh g : Prog × Lay} {gs : List (Prog × Lay)} {x x' : Adv} {hm : HiddenVerifierText.Map}
attribute [local irreducible] Im.ok Im.wrap Im.lf tagsM checkP HiddenChild.checkAsk HiddenChild.okAll HiddenChild.text leafOf calls kc CompiledCircuits.lanes Wits cutsM headM Cuts.runs Runs.stm Runs.calls Runs.items Lf.Cell OP.run instQ slot Kids sec
  MergeTowerImage.opn ByteImages.hash unitP unit2 DownC Fill DecC EndB EndW LedgerRules.Chain.Tr TU.Tree Mca TU.Steps TU.RareB Ideal.Rare Im.tow in
/-- End. The computed tower is sound; and for every sound reading, the computed one among them, the bounds of the steps and their chain. -/
theorem imageU_named (o : c.imageU m a f aL pin p p' L L' gh g gs x x' hm = true) : ByteImages.hash m = pin ∧
    ∃ (h : c.ts = 1) (k : c.ok = true), (∃ j, (MergeTowerImage.opn m).Sound (adM m f) ((MergeTowerImage.opn m).tow a (adM m f) j)) ∧ (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ DownC (aM m f true).ex L gh · h) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    ∀ t (z : (MergeTowerImage.opn m).Sound (adM m f) t), (TU.RareB z.ok.1 (¬ t.DownW ·) ∧ TU.Steps z.ok.1) ∧ let I := c.instQ h c.chid QuadByteHash.p12; ∀ (M : Lim), M.two = true → ∀ Ln ch s A,
      AccU I.o c.P c.Hs M Ln (capU m) (fun l ev => (wrapU m l ev).run Rows.E) ch s A → ∀ D, t.DownW D →
      let r := fun q : Pack W4 × LedgerRules.Bytes => (cutsM I.o c.P q.1 q.2).runs; let w := fun q : Pack W4 × LedgerRules.Bytes => wrapU m ((r q).stm I.o) (q.2.drop (headM q.1 q.2))
      (∀ q ∈ A, (w q).run Rows.E = true → (w q).Runs (BlakeCipher.prim t.π (· ∈ D)) true) →
      ∃ V, (V.length ≤ 1024 * A.length ∧ ∀ y ∈ V, t.DecW D y ∧ ∃ q ∈ A, y.2.2 ∈ ((r q).stm I.o).map qw) ∧ t.Walk t.R V fun V0 X => TU.Floor z.ok.1 V0 fun W0 => let W := CompiledCircuits.lanes W0
        ∀ E, DownC (aM m f true).ex L gh E h → (∀ w, (true, w) ∈ W → ∀ y, (leafOf (vM m true) (eM m true) (aM m f true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ E)) (aM m f true).ex y w) →
        ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ Y ⊆ W, (∀ w, (true, w) ∈ Y → c.DecC E (ev w (gh.2.var 247)) (tb w)) ∧
          let B := A.flatMap (fun q => (r q).calls I.o) ++ kc (calls t X); let F := fitInst h k c.chid QuadByteHash.p12
          let un := .inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)
          Tg B ∧ EndB F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid) ∧ (c.r ≠ 0 → EndW F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid)) := by
  classical
  obtain ⟨o, k2⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨u, o⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨kc, ks⟩ := Bool.and_eq_true_iff.1 k2
  obtain ⟨e, z⟩ := Im.ok_named o
  have kv : c.checkP (eM m true) (aM m f true).ex p L gh x = true := by simp only [checkC, Bool.and_eq_true] at kc; exact kc.1.1.1.1
  replace ks : c.check .s (eM m false) (aM m f false).ex p' L' gs x' = true := ks
  have h : c.ts = 1 := by unfold checkP at kv; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at kv; exact kv.1.1.2.1
  have k := okP kv; have F := fitInst h k c.chid QuadByteHash.p12; have hP := c.ok_P k
  refine ⟨m_opn m ▸ e, h, k, z, rareC h kc mca, fun t z => ⟨⟨TU.stepW z.ok, TU.steps _⟩, ?_⟩⟩
  intro I M two Ln ch s A acc D d r w top
  obtain ⟨n1, n2, n3⟩ := acc.node
  obtain ⟨V, x1, x2⟩ := z.fin d (A.map fun q => (((r q).stm I.o).map qw, ⟨(q.2.drop (headM q.1 q.2)).toArray⟩))
  rw [List.length_map] at x1
  refine ⟨V, ⟨x1.1, fun m u => (x1.2 m u).imp_right fun ⟨_, v, w⟩ => (List.mem_map.1 v).imp fun _ v => ⟨v.1, by rw [← v.2] at w; exact w⟩⟩, x2.mono fun _ X y => y.mono fun W0 y => ?_⟩
  intro W E dc hand
  obtain ⟨tb, t1, kid⟩ := kids (v := vM m) (e := eM m) (a := aM m f) dc hand
  have ey : ∀ w, w ∈ W.filter (fun w => ∃ y, (leafOf (vM m w.1) (eM m w.1) (aM m f w.1)).Cell y w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = Y at ey
  refine ⟨tb, Y, fun w u => ((ey w).1 u).1, fun w u => ((ey _).1 u).2.elim (t1 w ((ey _).1 u).1), ?_⟩
  intro B F' un
  have : End F ch k true un (sigs gs ·.2) B Y := by
    refine floorM (Ln := Ln) (s := s) (n := t.R) (E := fun w y => (leafOf (vM m w.1) (eM m w.1) (aM m f w.1)).Cell y w.2) hP _ (gives k)
      (fun w u y v => unit2_ok (v := vM m) (c := eM m) (a := aM m f) hP c.au_nat (parts F ks).2.2.1 v fun b => by
        obtain ⟨_, w⟩ := w; cases b; exact reads_p (v := vM m) (e := eM m) (a := aM m f) kv k kid w ((ey _).1 u).1 y v) ⟨n1, fun i v => ?_⟩
    obtain ⟨l, v1, v⟩ := List.mem_flatMap.1 v; obtain ⟨_, v2, v⟩ := List.mem_flatMap.1 v; obtain ⟨q, mq, rfl⟩ := List.mem_map.1 (n2 l v1 _ v2)
    exact ⟨r q, (n3 q mq).1 (by simp only [Pack.stmt, two] at v ⊢; exact v), fun _ j => List.mem_append_left _ (List.mem_flatMap.2 ⟨q, mq, j⟩), fun n j =>
      LedgerRules.Chain.Tr.mono (fun _ _ _ => id) (fun _ _ => id) (fun _ => LedgerRules.Chain.Base.mono (fun _ _ _ => id) (fun _ _ => id) fun _ =>
        .imp (.imp fun w z => ⟨(ey w).2 ⟨z.1, _, z.2⟩, z.2⟩) (.imp fun w z => ⟨(ey w).2 ⟨z.1, _, z.2⟩, z.2⟩)) _ _ <|
      tree' (l := fun b => leafOf (vM m b) (eM m b) (aM m f b)) hP (fitM F (Bool.and_eq_true_iff.1 u).2 z.par.2.2.2) (fun b => (z.par.2.2.1 _ (by cases b <;> decide)).trans (lfM b)) _
        (y _ (List.mem_map_of_mem mq) (top q mq (n3 q mq).2) _ (List.mem_map_of_mem j))⟩
  have := this.kp n1
  exact ⟨callsU_tg A r _, this, fun n => EndB.words F n this⟩
attribute [local irreducible] Im.okG Im.wrapG Im.preG GSeal.ImagePinning.fdOf Im.lf tagsM checkP HiddenChild.checkAsk HiddenChild.okAll HiddenChild.text leafOf calls kc CompiledCircuits.lanes Wits cutsM headM Cuts.runs Runs.stm Runs.calls Runs.items Lf.Cell OP.run instQ slot Kids sec
  MergeTowerImage.opn Im.opnG unitP unit2 DownC Fill DecC EndB EndW LedgerRules.Chain.Tr TU.Tree Mca TU.Steps TU.RareB Ideal.Rare Im.tow in
/-- End. The computed tower is sound; and for every sound reading, the computed one among them, the bounds of the steps and their chain. -/
theorem imageG_named (o : c.imageG m a f aL pin p p' L L' gh g gs x x' hm = true) : GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin ∧
    ∃ (h : c.ts = 1) (k : c.ok = true), (∃ j w, (Im.opnG m).Wraps pin w ∧ (Im.opnG m).SoundG (adM m f) pin ((Im.opnG m).tow a (adM m f) j) w) ∧ (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ DownC (aM m f true).ex L gh · h) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    ∀ t gw (z : (Im.opnG m).SoundG (adM m f) pin t gw), ((∀ Q : ℕ, GSeal.ideal.Rare (¬ gw.Down ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257)) ∧ TU.Steps z.ok) ∧ let I := c.instQ h c.chid QuadByteHash.p12; ∀ (M : Lim), M.two = true → ∀ ptr pa Ln ch s A,
      AccU I.o c.P c.Hs M Ln (capU m) (fun l ev => (wrapG m pin ptr pa l ev).run GSeal.ImagePinning.gB) ch s A → ∀ D, gw.Down D →
      let r := fun q : Pack W4 × LedgerRules.Bytes => (cutsM I.o c.P q.1 q.2).runs; let w := fun q : Pack W4 × LedgerRules.Bytes => wrapG m pin ptr pa ((r q).stm I.o) (q.2.drop (headM q.1 q.2))
      (∀ q ∈ A, (w q).run GSeal.ImagePinning.gB = true → (w q).Runs (GSeal.prim (· ∈ D)) true) →
      ∃ V, gw.Got D (A.map fun q => ((r q).stm I.o).map encW) V ∧ t.Walk t.R V fun V0 X => TU.Floor z.ok V0 fun W0 => let W := CompiledCircuits.lanes W0
        ∀ E, DownC (aM m f true).ex L gh E h → (∀ w, (true, w) ∈ W → ∀ y, (leafOf (vM m true) (eM m true) (aM m f true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ E)) (aM m f true).ex y w) →
        ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ Y ⊆ W, (∀ w, (true, w) ∈ Y → c.DecC E (ev w (gh.2.var 247)) (tb w)) ∧
          let B := A.flatMap (fun q => (r q).calls I.o) ++ kc (calls t X); let F := fitInst h k c.chid QuadByteHash.p12
          let un := .inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)
          Tg B ∧ EndB F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid) ∧ (c.r ≠ 0 → EndW F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid)) := by
  classical
  obtain ⟨o, k2⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨u, o⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨kc, ks⟩ := Bool.and_eq_true_iff.1 k2
  obtain ⟨e, z⟩ := Im.okG_named o
  have kv : c.checkP (eM m true) (aM m f true).ex p L gh x = true := by simp only [checkC, Bool.and_eq_true] at kc; exact kc.1.1.1.1
  replace ks : c.check .s (eM m false) (aM m f false).ex p' L' gs x' = true := ks
  have h : c.ts = 1 := by unfold checkP at kv; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at kv; exact kv.1.1.2.1
  have k := okP kv; have F := fitInst h k c.chid QuadByteHash.p12; have hP := c.ok_P k
  refine ⟨m_opnG m ▸ e, h, k, z, rareC h kc mca, fun t gw z => ⟨⟨gw.rare z.ok, TU.steps _⟩, ?_⟩⟩
  intro I M two ptr pa Ln ch s A acc D d r w top
  obtain ⟨n1, n2, n3⟩ := acc.node
  obtain ⟨V, x1, x2⟩ := z.fin (ptr := ptr) (pa := pa) d (A.map fun q => (((r q).stm I.o).map encW, ⟨(q.2.drop (headM q.1 q.2)).toArray⟩))
  rw [List.map_map] at x1
  refine ⟨V, x1, x2.mono fun _ X y => y.mono fun W0 y => ?_⟩
  intro W E dc hand
  obtain ⟨tb, t1, kid⟩ := kids (v := vM m) (e := eM m) (a := aM m f) dc hand
  have ey : ∀ w, w ∈ W.filter (fun w => ∃ y, (leafOf (vM m w.1) (eM m w.1) (aM m f w.1)).Cell y w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = Y at ey
  refine ⟨tb, Y, fun w u => ((ey w).1 u).1, fun w u => ((ey _).1 u).2.elim (t1 w ((ey _).1 u).1), ?_⟩
  intro B F' un
  have : End F ch k true un (sigs gs ·.2) B Y := by
    refine floorM (Ln := Ln) (s := s) (n := t.R) (E := fun w y => (leafOf (vM m w.1) (eM m w.1) (aM m f w.1)).Cell y w.2) hP _ (gives k)
      (fun w u y v => unit2_ok (v := vM m) (c := eM m) (a := aM m f) hP c.au_nat (parts F ks).2.2.1 v fun b => by
        obtain ⟨_, w⟩ := w; cases b; exact reads_p (v := vM m) (e := eM m) (a := aM m f) kv k kid w ((ey _).1 u).1 y v) ⟨n1, fun i v => ?_⟩
    obtain ⟨l, v1, v⟩ := List.mem_flatMap.1 v; obtain ⟨_, v2, v⟩ := List.mem_flatMap.1 v; obtain ⟨q, mq, rfl⟩ := List.mem_map.1 (n2 l v1 _ v2)
    exact ⟨r q, (n3 q mq).1 (by simp only [Pack.stmt, two] at v ⊢; exact v), fun _ j => List.mem_append_left _ (List.mem_flatMap.2 ⟨q, mq, j⟩), fun n j =>
      LedgerRules.Chain.Tr.mono (fun _ _ _ => id) (fun _ _ => id) (fun _ => LedgerRules.Chain.Base.mono (fun _ _ _ => id) (fun _ _ => id) fun _ =>
        .imp (.imp fun w z => ⟨(ey w).2 ⟨z.1, _, z.2⟩, z.2⟩) (.imp fun w z => ⟨(ey w).2 ⟨z.1, _, z.2⟩, z.2⟩)) _ _ <|
      tree' (l := fun b => leafOf (vM m b) (eM m b) (aM m f b)) hP (fitM F (Bool.and_eq_true_iff.1 u).2 z.par.2.2.2) (fun b => (z.par.2.2.1 _ (by cases b <;> decide)).trans (lfG b)) _
        (y _ (List.mem_map_of_mem mq) (top q mq (n3 q mq).2) _ (List.mem_map_of_mem j))⟩
  have := this.kp n1
  exact ⟨callsU_tg A r _, this, fun n => EndB.words F n this⟩
attribute [local irreducible] Im.wrap cutsM headM Cuts.runs Runs.stm OP.run instQ sec DownC Fill DecC EndB EndW leafOf calls kc imageU Im.tow in
/-- imageU_named for the node -/
theorem nodeU_named (o : c.imageU m a f aL pin p p' L L' gh g gs x x' hm = true) : ∃ (h : c.ts = 1) (k : c.ok = true) (j : _), let t := (MergeTowerImage.opn m).tow a (adM m f) j; ∃ z : (MergeTowerImage.opn m).Sound (adM m f) t,
    let I := c.instQ h c.chid QuadByteHash.p12; ∀ (M : Lim), M.two = true → ∀ Lb ls ch s A, AccW I.o c.P c.Hs M Lb (capU m) (fun l ev => (wrapU m l ev).run Rows.E) ls ch s A →
      LaneRun I.o c.P Lb ls ch s.2 ∧ ∀ D, t.DownW D → let l := fun q : Pack W4 × LedgerRules.Bytes => (cutsM I.o c.P q.1 q.2).runs.stm I.o
      (∀ q ∈ A, ∀ y ∈ (wrapU m (l q) (q.2.drop (headM q.1 q.2))).calls Rows.E, BlakeCipher.prim t.π (· ∈ D) y) →
      ∃ V, (V.length ≤ 1024 * A.length ∧ ∀ y ∈ V, t.DecW D y ∧ ∃ q ∈ A, y.2.2 ∈ (l q).map qw) ∧ t.Walk t.R V fun V0 X => TU.Floor z.ok.1 V0 fun W =>
        ∀ E, DownC (aM m f true).ex L gh E h → HandC m f W E → EndU L L' gh gs h k ch A X W E :=
  have ⟨_, h, k, ⟨j, z⟩, _, y⟩ := imageU_named o
  ⟨h, k, j, z, fun M two _ _ _ _ _ a => ⟨a.lane (c.ok_P k) (slot (fitInst h k c.chid QuadByteHash.p12) k), fun _ d u => (y _ z).2 M two _ _ _ _ a.acc _ d fun q v w => w ▸ OP.runs_of_calls _ _ (u q v)⟩⟩
#print axioms nodeU_named
#print axioms imageU_named
#print axioms imageG_named
end CompiledCircuits.Cfg
