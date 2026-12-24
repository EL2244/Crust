import LedgerRules.MergingBytesToEvents
import TowerBytes.TowerWrapUnderG
import TowerProofs.TowerRunSteps
/-! The merging profile with the wrap under G (BLAKE2b), and both forms with the bounds of their steps. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.MergeTowerImage
variable {σ τ ρ : Type} (c : Cfg) (m : ByteArray) (a : Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (pin : Rows.D) (p p' : Prog) (L L' : Lay) (gh g : Prog × Lay) (gs : List (Prog × Lay)) (x x' : Adv) (hm : HiddenVerifierText.Map)
/-- The test: four ranks, net, branch, ids; tower, tags; V with its child (both readings); S. c and the pin are its parameters, all else is advice -/
def imageG : Bool := let J := Im.opnG m
  ((hw (sec m 2) 1 :: [8, 9, 23, 87, 56, 120].map (hw m) = [4, c.net, c.branch, 8, 10, 1, 1] && c.tagsM J) && J.okG a (adM m f) aL pin) &&
  (c.checkC (sec m 6) (sec m 7) p L gh x hm g && c.check .s (sec m 17) (sec m 18) p' L' gs x')
/-- the wrap check on a stamp (salt, proof); ptr, pa only choose memo slots -/
def wrapG (ptr : ReferenceVerifier.Tm → ℕ) (pa : Array TowerProofs.Q → ℕ) (l : List W4) (ev : LedgerRules.Bytes) : GSeal.ImagePinning.P := (Im.opnG m).wrapG ((Im.opnG m).preG pin ptr pa) (l.map encW) ⟨ev.toArray⟩
/-- the child's step; premise as in stepKid -/
def RareC (ex : ByteArray) (L : Lay) (gh : Prog × Lay) (h : c.ts = 1) : Prop := Mca → ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ DownC ex L gh · h) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))
theorem m_opnG : (Im.opnG m).m = m := rfl
theorem lf_m {J J2 : Im} {f j} (e : J.m = J2.m) : J.lf f j = J2.lf f j := by unfold Im.lf Im.sh; rw [e]
variable {c m a f aL pin p p' L L' gh g gs x x' hm}
attribute [local irreducible] DownC checkC Mca Ideal.Rare in
theorem rareC {c0 ex} (h) (k : c.checkC c0 ex p L gh x hm g = true) : c.RareC ex L gh h := fun a _ q => TowerProofs.ChildLayoutSteps.bun.ideal.rare0 (¬ DownC ex L gh · h) fun A u => stepKid h k a q A u
theorem lfG (b : Bool) : ((Im.opnG m).lf (adM m f) (!b).toNat).norm = leafOf (vM m b) (eM m b) (aM m f b) := (congrArg Lf.norm (lf_m ((m_opnG m).trans (m_opn m).symm))).trans (lfM b)
attribute [local irreducible] Im.okG Im.wrapG Im.preG GSeal.ImagePinning.fdOf Im.lf tagsM checkP HiddenChild.checkAsk HiddenChild.okAll HiddenChild.text leafOf calls kc CompiledCircuits.lanes Wits cutsM headM Cuts.runs Runs.stm Runs.calls Runs.items Lf.Cell OP.run instQ slot Kids sec
  MergeTowerImage.opn Im.opnG unitP unit2 DownC Fill DecC EndB EndW LedgerRules.Chain.Tr TU.Tree in
/-- End. Gw.rare and TU.steps bound the failure of Gw.Down, Down, DownB and the leaf step, stepKid (on checkC, with MCA among its premises) that of DownC, one ideal primitive each;
    each hand-off (the next log holds the calls in hand and is good) is the heuristic. B = calls of the stamp checks and of the decoded nodes. -/
theorem imageG_end (o : c.imageG m a f aL pin p p' L L' gh g gs x x' hm = true) : GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin ∧ c.checkC (eM m true) (aM m f true).ex p L gh x hm g = true ∧
    ∃ (h : c.ts = 1) (k : c.ok = true) (t : TU) (gw : t.Gw) (z : (Im.opnG m).SoundG (adM m f) pin t gw), let I := c.instQ h c.chid QuadByteHash.p12; ∀ (M : Lim), M.two = true → ∀ ptr pa Ln ch s A,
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
  obtain ⟨e, t, gw, z⟩ := Im.okG_all o
  have kv : c.checkP (eM m true) (aM m f true).ex p L gh x = true := by simp only [checkC, Bool.and_eq_true] at kc; exact kc.1.1.1.1
  replace ks : c.check .s (eM m false) (aM m f false).ex p' L' gs x' = true := ks
  have h : c.ts = 1 := by unfold checkP at kv; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at kv; exact kv.1.1.2.1
  have k := okP kv; have F := fitInst h k c.chid QuadByteHash.p12; have hP := c.ok_P k
  refine ⟨m_opnG m ▸ e, kc, h, k, t, gw, z, ?_⟩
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
attribute [local irreducible] Im.ok Im.wrap Im.lf tagsM checkP HiddenChild.checkAsk HiddenChild.okAll HiddenChild.text leafOf calls kc CompiledCircuits.lanes Wits cutsM headM Cuts.runs Runs.stm Runs.calls Runs.items Lf.Cell OP.run instQ slot Kids sec
  MergeTowerImage.opn ByteImages.hash unitP unit2 DownC Fill DecC EndB EndW LedgerRules.Chain.Tr TU.Tree RareC TU.Steps TU.RareB Ideal.Rare TU.Walk TU.Floor in
/-- One statement: the test gives the bound of each step (top, a rank, batch, leaves, child) and the chain of them -/
theorem imageU_all (o : c.imageU m a f aL pin p p' L L' gh g gs x x' hm = true) : ByteImages.hash m = pin ∧
    ∃ (h : c.ts = 1) (k : c.ok = true) (t : TU) (z : (MergeTowerImage.opn m).Sound (adM m f) t), (TU.RareB z.ok.1 (¬ t.DownW ·) ∧ TU.Steps z.ok.1 ∧ c.RareC (aM m f true).ex L gh h) ∧ let I := c.instQ h c.chid QuadByteHash.p12; ∀ (M : Lim), M.two = true → ∀ Ln ch s A,
      AccU I.o c.P c.Hs M Ln (capU m) (fun l ev => (wrapU m l ev).run Rows.E) ch s A → ∀ D, t.DownW D →
      let r := fun q : Pack W4 × LedgerRules.Bytes => (cutsM I.o c.P q.1 q.2).runs; let w := fun q : Pack W4 × LedgerRules.Bytes => wrapU m ((r q).stm I.o) (q.2.drop (headM q.1 q.2))
      (∀ q ∈ A, (w q).run Rows.E = true → (w q).Runs (BlakeCipher.prim t.π (· ∈ D)) true) →
      ∃ V, (V.length ≤ 1024 * A.length ∧ ∀ y ∈ V, t.DecW D y ∧ ∃ q ∈ A, y.2.2 ∈ ((r q).stm I.o).map qw) ∧ t.Walk t.R V fun V0 X => TU.Floor z.ok.1 V0 fun W0 => let W := CompiledCircuits.lanes W0
        ∀ E, DownC (aM m f true).ex L gh E h → (∀ w, (true, w) ∈ W → ∀ y, (leafOf (vM m true) (eM m true) (aM m f true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ E)) (aM m f true).ex y w) →
        ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ Y ⊆ W, (∀ w, (true, w) ∈ Y → c.DecC E (ev w (gh.2.var 247)) (tb w)) ∧
          let B := A.flatMap (fun q => (r q).calls I.o) ++ kc (calls t X); let F := fitInst h k c.chid QuadByteHash.p12
          let un := .inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)
          Tg B ∧ EndB F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid) ∧ (c.r ≠ 0 → EndW F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid)) :=
  have ⟨e, kc, h, k, t, z, y⟩ := imageU_end o; ⟨e, h, k, t, z, ⟨TU.stepW z.ok, TU.steps _, rareC h kc⟩, y⟩
attribute [local irreducible] Im.okG Im.wrapG Im.preG GSeal.ImagePinning.fdOf Im.lf tagsM checkP HiddenChild.checkAsk HiddenChild.okAll HiddenChild.text leafOf calls kc CompiledCircuits.lanes Wits cutsM headM Cuts.runs Runs.stm Runs.calls Runs.items Lf.Cell OP.run instQ slot Kids sec
  MergeTowerImage.opn Im.opnG unitP unit2 DownC Fill DecC EndB EndW LedgerRules.Chain.Tr TU.Tree RareC TU.Steps TU.RareB Ideal.Rare TU.Walk TU.Floor in
/-- One statement: the test gives the bound of each step (top, a rank, batch, leaves, child) and the chain of them -/
theorem imageG_all (o : c.imageG m a f aL pin p p' L L' gh g gs x x' hm = true) : GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin ∧
    ∃ (h : c.ts = 1) (k : c.ok = true) (t : TU) (gw : t.Gw) (z : (Im.opnG m).SoundG (adM m f) pin t gw), ((∀ Q : ℕ, GSeal.ideal.Rare (¬ gw.Down ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257)) ∧ TU.Steps z.ok ∧ c.RareC (aM m f true).ex L gh h) ∧ let I := c.instQ h c.chid QuadByteHash.p12; ∀ (M : Lim), M.two = true → ∀ ptr pa Ln ch s A,
      AccU I.o c.P c.Hs M Ln (capU m) (fun l ev => (wrapG m pin ptr pa l ev).run GSeal.ImagePinning.gB) ch s A → ∀ D, gw.Down D →
      let r := fun q : Pack W4 × LedgerRules.Bytes => (cutsM I.o c.P q.1 q.2).runs; let w := fun q : Pack W4 × LedgerRules.Bytes => wrapG m pin ptr pa ((r q).stm I.o) (q.2.drop (headM q.1 q.2))
      (∀ q ∈ A, (w q).run GSeal.ImagePinning.gB = true → (w q).Runs (GSeal.prim (· ∈ D)) true) →
      ∃ V, gw.Got D (A.map fun q => ((r q).stm I.o).map encW) V ∧ t.Walk t.R V fun V0 X => TU.Floor z.ok V0 fun W0 => let W := CompiledCircuits.lanes W0
        ∀ E, DownC (aM m f true).ex L gh E h → (∀ w, (true, w) ∈ W → ∀ y, (leafOf (vM m true) (eM m true) (aM m f true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ E)) (aM m f true).ex y w) →
        ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ Y ⊆ W, (∀ w, (true, w) ∈ Y → c.DecC E (ev w (gh.2.var 247)) (tb w)) ∧
          let B := A.flatMap (fun q => (r q).calls I.o) ++ kc (calls t X); let F := fitInst h k c.chid QuadByteHash.p12
          let un := .inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)
          Tg B ∧ EndB F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid) ∧ (c.r ≠ 0 → EndW F k ch true un (sigs gs ·.2) B Y QuadByteHash.p12 (Cfg.lanes c.chid)) :=
  have ⟨e, kc, h, k, t, gw, z, y⟩ := imageG_end o; ⟨e, h, k, t, gw, z, ⟨gw.rare z.ok, TU.steps _, rareC h kc⟩, y⟩
#print axioms imageU_all
#print axioms imageG_all
end CompiledCircuits.Cfg
