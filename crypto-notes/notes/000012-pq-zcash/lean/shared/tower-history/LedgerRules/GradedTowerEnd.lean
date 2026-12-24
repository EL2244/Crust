import LedgerRules.ChildStepFree
import TowerBytes.NarrowSliceEnd
import TowerProofs.IndexedChildQuantum
/-! imageBase_end ON THE GRADED TOWER: four steps, each at its own error, classical and quantum, no cap on the calls. Logs are asked on the slices only. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
/-- a round of the child errs at most 2^-eC -/
def eC : ℕ := 140
section
open TowerField TowerProofs Finset Classical LedgerRules.ChainCircuits.ChildWeights
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
/-- cells of the child's slice (a step with its squeezes) are a random function, asked T times (QB) -/
def QC (T : ℕ) (E : Finset (Rows.In × TowerProofs.ChildLayoutSteps.Cell) → Prop) (e : ℝ) : Prop := QB T (fun D => E (db ∅ D)) e (T / 2 ^ 256)
theorem QC.imp {T b} {E P : Finset (Rows.In × TowerProofs.ChildLayoutSteps.Cell) → Prop} (h : QC T P b) (g : ∀ D, E D → P D) : QC T E b := QB.imp h fun _ => g _
namespace HiddenChild
open TowerProofs.HiddenFolds (ek cd s0 s1 s2)
attribute [local irreducible] text zs MaskedVerifierText.go okS checkAsk MaskedVerifierText.check ChildOpening.okH OmPolyForm.omOk in
theorem child_q {pk} (k : okAll (chid pk) = true) (o : OmPolyForm.omOk (SP pk) = true) {T cap find pv m p L} (h : checkAsk (SP pk) T cap find pv m p L = true) (N : ℕ) : QC N (¬ DownC pk T cap m pv ·) (1 / 2 ^ eC) := by
  have c := checkAsk_sound h; have s := child_sound k o HiddenFolds.mca_hcChild
  refine QB.imp (TowerProofs.ChildLayoutSteps.knowHB (N := MaskedVerifierText.hf (text (SP pk))) s (by positivity) N) fun D => mt fun d => ⟨fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => ?_, fun w x => ?_⟩
  · cases db_fun a a'; exact b.symm.trans b'
  have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := MaskedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  obtain ⟨tr, n, r⟩ := d a z; obtain ⟨u, z, f, b, r⟩ := r _ y
  exact ⟨e.2, tr, a, _, f, n, y.1, (fol k o e.1).1, ⟨u, z, b⟩, fun be => holds HiddenChild.gen (fun _ _ => HiddenFolds.cd_ex.choose_spec.1 _ _) be r⟩
end HiddenChild
end
section
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (I : Inst) (P : Par) (Hs : Hist) (Ln : Lane W4) (i : (famA τ ρ adv).ι) (Φ : List (Blk W4 × List (Mt W4)) → List (Bool × (ℕ → TowerField.K)) → Prop)
/-! StepH, StepK, ChainTop with the logs asked on the slices only (nH, zc) -/
def StepHN (D : ((famA τ ρ adv).t i).toBt.Lg) : Prop := ∀ V, ∃ L, GotH i D V L ∧ ∀ (e : Ty → Prop) ch st,
  Play I P Hs Ln (fun y => e y ∨ (opn i.1).EvC (nH (TowerProofs.BlakeCipher.prim _ (· ∈ D))) V y) ch st → Play I P Hs Ln (fun y => e y ∨ ((famA τ ρ adv).t i).EvBase Bt.RealK L y) ch st
def StepKN (D : ((famA τ ρ adv).t i).LgK) : Prop := ∀ lf (L : TLanes.Lv), ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hkA i) D w.1 w.2) ∧
  ∀ ch st, Play I P Hs Ln (fun y => (opn i.1).Bare (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim _ (· ∈ D))) lf y ∨ ((famA τ ρ adv).t i).EvBase (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim _ (· ∈ D))) L y) ch st → Φ ch (W.map fun w => (w.1 == 0, w.2))
def ChainN : Prop := let J := opn i.1; let t := (famA τ ρ adv).t i
  ∀ ptr pa cut M ch st A, AccTop I P Hs Ln M (stamp J cut (J.pre ptr pa)) ch st A → let lf := A.flatMap (lfs cut)
  ∀ DG, (∀ e ∈ A.flatMap (obs J cut), ∀ c ∈ (chkAt i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) c) → StepG I P Hs Ln i DG →
  ∃ X : List (Ob × TLanes.Lv × Bs), X.map (·.1) = A.flatMap (obs J cut) ∧ (∀ x ∈ X, GotA i DG x.1 x.2.1 x.2.2) ∧ let V := X.flatMap (·.2.2)
  ∀ DH, (∀ v ∈ V, ∀ c ∈ (J.cli v.1 v.2).calls TowerProofs.Rows.E, nH (TowerProofs.BlakeCipher.prim t.π (· ∈ DH)) c) → StepHN I P Hs Ln i DH → ∃ L', GotH i DH V L' ∧ let L := X.flatMap (·.2.1) ++ L'
  ∀ DK, (∀ b ∈ lf, ∀ c ∈ (J.leaf b).calls TowerProofs.KeccakPerm.kL, TowerProofs.KeccakPrograms.ByteWires.onL (TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK))) c) →
    (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) (TowerProofs.KeccakPrograms.gate y.2 c)) → StepKN I P Hs Ln i Φ DK →
  ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hkA i) DK w.1 w.2) ∧ Φ ch (W.map fun w => (w.1 == 0, w.2))
variable {I P Hs Ln i Φ}
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj Cel Im.chk Im.pre chkAt
theorem stepGSlice {D} (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (e : (opn i.1).h = pq (I.cv DomainTagNumber.it)) (d : DownI i D) : StepG I P Hs Ln i D := fun ptr pa cut _ _ _ _ A a k => by
  obtain ⟨x, y⟩ := a.node
  obtain ⟨X, g, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × TLanes.Lv × Bs => GotA i D z.1 z.2.1 z.2.2 ∧ (opn i.1).claim (fun y => ((famA τ ρ adv).t i).EvBase Bt.RealK z.2.1 y ∨ (opn i.1).EvC Nt.RealB z.2.2 y) z.1)
    (A.flatMap (obs (opn i.1) cut)) fun o m => have ⟨q, m, v⟩ := mem_flatMap.1 m; have ⟨L, V, z⟩ := d ptr pa o ((k q m (x q m)).2 o v); ⟨(L, V), z⟩
  refine ⟨X, u, fun z m => (g z m).1, y.mono fun _ m => ?_⟩
  obtain ⟨q, v, rfl⟩ := mem_map.1 m; have r := Bool.and_eq_true_iff.1 (k q v (x q v)).1
  refine hasTop n e (of_decide_eq_true r.1) (fun b w => .inl (.inl ⟨b, mem_flatMap.2 ⟨q, v, w⟩, ?_, all_eq_true.1 r.2 b w, rfl⟩)) fun o w => ?_
  · unfold lfs at w; generalize cut q = z at w; cases z; swap; cases w
    obtain ⟨_, -, rfl⟩ := mem_map.1 w; exact Nat.mod_lt _ (by decide)
  · obtain ⟨z, t, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w⟩ : o ∈ X.map (·.1))
    exact (g z t).2.mono fun _ => .imp (fun ⟨l, _, p, r⟩ => .inr ⟨l, _, mem_flatMap.2 ⟨z, t, p⟩, r⟩) fun ⟨l, p, r⟩ => ⟨l, mem_flatMap.2 ⟨z, t, p⟩, r⟩
theorem stepHN {D} (d : (opn i.1).DownU ((famA τ ρ adv).t i) D) : StepHN I P Hs Ln i D := fun V => (d V).imp fun _ z => ⟨⟨z.1, z.2.1⟩, fun _ _ _ => .mono fun y => .imp_right (z.2.2 y)⟩
theorem stepKN {D} (f : ∀ (W : List (ℕ × (ℕ → TowerField.K))) ch st, Play I P Hs Ln (fun y => ∃ w, (y.1, w) ∈ W ∧ Cel (opn i.1) y.1 y.2 w) ch st → Φ ch (W.map fun w => (w.1 == 0, w.2))) (d : DownKU i D) :
    StepKN I P Hs Ln i Φ D := fun lf L => (d lf L).imp fun W z => ⟨z.1, z.2.1, fun ch st x => f W ch st (x.mono z.2.2)⟩
theorem chainN : ChainN I P Hs Ln i Φ := fun ptr pa cut _ ch st A a DG r g => by
  refine (g ptr pa cut _ _ _ _ _ a fun q m k => have k := Bool.and_eq_true_iff.1 k; ⟨k.1, fun e u => (chkAt_eq i.2.el.1).trans (all_eq_true.1 k.2 e u) ▸
    OP.runs_of_calls _ _ (r e (mem_flatMap.2 ⟨q, m, u⟩))⟩).imp fun X y => ⟨y.1, y.2.1, fun DH r1 d1 => (d1 _).imp fun L' z => ⟨z.1, fun DK r0 r0' d0 => (d0 _ _).imp fun W u =>
    ⟨u.1, u.2.1, u.2.2 ch st ((z.2 _ ch st (y.2.2.mono fun y => .imp_right fun ⟨e, n, p, q⟩ => ⟨e, n, Im.run_of p ▸ OP.runs_of_calls _ _ (r1 e n), q⟩)).mono fun y v => ?_)⟩⟩⟩
  obtain (⟨b, m, u, v, w⟩ | ⟨u, _, m, v⟩) | ⟨u, _, m, v⟩ := v
  exacts [.inl ⟨b, m, u, v ▸ OP.runs_of_calls _ _ (r0 b m), w⟩, have m := mem_append_left _ m; .inr ⟨u, _, m, v.1, fun i j => r0' _ m i j (v.2 i j)⟩,
    have m := mem_append_right _ m; .inr ⟨u, _, m, v.1, fun i j => r0' _ m i j (v.2 i j)⟩]
end
namespace Cfg
section
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk checkP in
theorem kidQuant {c : Cfg} {c0 ex p L gh x m g} (h : c.ts = 1) (k : c.checkC c0 ex p L gh x m g = true) (N : ℕ) : QC N (¬ DownC ex L gh · h) (1 / 2 ^ eC) := by
  simp only [checkC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at k
  obtain ⟨⟨⟨⟨k, k3⟩, sv⟩, o1⟩, om⟩ := k
  refine (HiddenChild.child_q (pk := c.chid) o1 ((CompiledPolyTest.omOk_eq _).symm.trans om) k3 N).imp fun ω => mt fun d y w z => ?_
  obtain ⟨-, tr, a, x, f, ac, -, ab, ca, H⟩ := d.2 w z.1
  obtain ⟨f', r1, r2⟩ := hy_fun d.1
  have o := okP k; obtain ⟨n, k, -⟩ := partsP (fitInst h o c.chid QuadByteHash.p12) k
  simp only [List.cons.injEq, and_true] at n
  have ec : cmpC realC = cmpC f' := by funext a b d e g; exact congrArg Prod.fst (real_graph _ _ _ _ _ _ _ (r2 _ _ _ _ _ fun s => absurd s.2 (by decide)))
  have r := (c.instQ h c.chid QuadByteHash.p12).real
  obtain ⟨_, ⟨b1, b2, rfl⟩, b3, b4⟩ := relL_sound (cutQuad_ok (o := (c.instQ h c.chid QuadByteHash.p12).o) c.vt_nat).natural r1 ⟨r.de, r.ed, ec ▸ r.H, ec ▸ r.M, r.num, r.lt⟩ k z.1.1 z.1.2.1 z.1.2.2
  rw [List.take_of_length_le (List.drop_eq_nil_iff.1 b4)] at b3
  have px : ∀ i < 55, ChildWeights.port x i = ⟨ev w (gh.2.var (193 + i))⟩ := fun i l => by rw [sv i l, ev_vr, ab i l]; rfl
  replace H := fun b : ∀ j < 8, ev w (gh.2.var (204 + 6 * j)) = 0 ∨ ev w (gh.2.var (204 + 6 * j)) = 1 => holds_congr (fun i l => px i (by omega)) (H fun j l => by
    rw [px _ (by omega), show 193 + (11 + 6 * j) = 204 + 6 * j by omega]; exact (b j l).imp (congrArg _) (congrArg _))
  refine ⟨_, ⟨tr, a, f, ac, by rwa [MaskedVerifierText.L0, UInt64.ofBitVec.inj (px 54 (by omega))] at ca, rfl⟩, H, _, _, rfl, b2.trans (congrArg decW z.2), ?_⟩
  rw [show c.Hs = _ from if_neg (by omega)]
  exact (cutQuad_ok c.vt_nat).join _ _ _ ((VIn.shape_iff c.P _ _).2 (Tr.vin.unit_ofVars _ _)) ((live_ok c.P).1 b1) (inn_of h n o b3 H)
end
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
variable {σ τ ρ : Type} (c : Cfg) (I : Inst) (Ln : Lane W4) {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (famA τ ρ adv).ι) (Φ : List (Blk W4 × List (Mt W4)) → List (Bool × Asg) → Prop)
/-- Steps at the margins mG, mH, mK of the image; Qs = the same events against quantum calls (FinGradedN) -/
def StepsX : Prop := let t := (famA τ ρ adv).t i; let J := opn i.1
  (∀ Q, TowerProofs.GSeal.ideal.Rare (¬ StepG I c.P c.Hs Ln i ·) ∅ Q (Q * (1 / 2 ^ (128 + mG J)) + Q ^ 2 / 2 ^ 257)) ∧ RareX (hkA i) (mH J) (StepHN I c.P c.Hs Ln i) ∧
  (∀ D0 Q, ∀ ω ∈ (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ TowerProofs.FamilyFormats.Wf t.κ2 e.1) →
    (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).Rare (¬ StepKN I c.P c.Hs Ln i Φ ·) D0 Q (TowerProofs.BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK J)) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
  (∀ T, EndTheorem.Qs i T (StepG I c.P c.Hs Ln i) (StepHN I c.P c.Hs Ln i) (StepKN I c.P c.Hs Ln i Φ)) ∧ ChainN I c.P c.Hs Ln i Φ
variable (m : ByteArray) (d : AdTop) (μ : HiddenVerifierText.Map) (g : Prog × Lay) (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (pin : TowerProofs.Rows.D)
/-- THE TEST: imageBase and the parts of okGraded beyond okBase -/
def imageGraded : Bool := (cids (opn m) && (tie m && setB (opn m))) && c.imageBase m d μ g a f aL row pin
variable {c m d μ g a f aL row pin}
theorem capC {R b} (h : ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare R ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ b) + 1 / 2 * Q ^ 2 / 2 ^ 256))) (Q : ℕ) : TowerProofs.ChildLayoutSteps.bun.ideal.Rare R ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ (b : ℕ)) + 1 / 2 * Q ^ 2 / 2 ^ 256)) := by
  refine (le_total _ _).elim (h Q) fun l => TowerProofs.Ideal.Rare.one ?_
  have : (2 ^ 131 : ℝ) ≤ Q := by exact_mod_cast l
  refine one_le_mul_of_one_le_of_one_le TowerProofs.BlakeCipher.rho1 (le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this 2) (by norm_num)) (by positivity)))); norm_num
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj okBase Cel StepG StepHN StepKN ChainN DownI DownKU Im.DownU cids setB tie mG mH mK check checkP checkC sec EndTop leafOf DecC StepCTop Last DownC
theorem downKN {I Φ} {i : (famA τ ρ adv).ι} (F : c.Fit I) (o : c.baseTop m d a f aL row pin = true) (x : exact (aB m true).ex = true)
    (k : ∀ ch st W, NodeTop I c.P c.Hs Ln (HasTop I fun b y => ∃ w, (b, w) ∈ W ∧ (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) ch st → Φ ch W) (z : i.1 = m) {D} : DownKU i D → StepKN I c.P c.Hs Ln i Φ D := by
  have e := fun b => cel_leaf m b ((Bool.forall_bool (p := fun b => exact (aB m b).ex = true)).2 ⟨Rel.exact (Bool.and_eq_true_iff.1 (parts F (laneS o)).2.2.1).1, x⟩ b)
  subst z; exact stepKN fun _ ch st y => k ch st _ (NodeTop.mono (fun _ => HasTop.mono fun b y ⟨w, u, v⟩ => ⟨w, List.mem_map.2 ⟨_, u, by cases b <;> rfl⟩, by rw [← e b]; exact v⟩) y)
variable (o : c.imageGraded m d μ g a f aL row pin = true)
include o
/-- k = the floor: assignments in clear -/
theorem stepsX {I Φ} (F : c.Fit I) (k : ∀ ch st W, NodeTop I c.P c.Hs Ln (HasTop I fun b y => ∃ w, (b, w) ∈ W ∧ (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) ch st → Φ ch W) :
    (TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ okGraded (opn m) a f aL row pin = true) ∧ ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.StepsX I Ln i Φ := by
  obtain ⟨w, o⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨w, w'⟩ := Bool.and_eq_true_iff.1 w; have v := (Bool.and_eq_true_iff.1 o).2
  have e := tagLift_it F v; have z := okGraded_of w w' (Bool.and_eq_true_iff.1 v).2; obtain ⟨u, y, -⟩ := FinGraded (τ := τ) (ρ := ρ) (adv := fun _ => (a, f)); obtain ⟨p, ⟨i, rfl⟩, -⟩ := u _ _ _ _ z
  have s := FinGradedN i w; have k := fun D => downKN (i := i) (D := D) Ln F v (partsCheck o).2 k rfl
  exact ⟨⟨p, z⟩, i, rfl, fun Q => (y _ Q).imp fun _ => mt fun z => stepGSlice e.1 e.2 (z i le_rfl), s.1.imp fun _ => stepHN, fun _ _ ω a b => (s.2.1 _ _ ω a b).imp fun D => mt (k D),
    fun T => (s.2.2.1 T).imp (fun _ z => stepGSlice e.1 e.2 (z i le_rfl)) (fun _ => stepHN) k, chainN⟩
theorem imageGraded_end : ∃ (n : c.ts = 1) (h : c.ok = true), ((TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ okGraded (opn m) a f aL row pin = true) ∧
    ∃ i : (famA τ ρ fun _ => (a, f)).ι, i.1 = m ∧ c.StepsX (c.instQ n c.chid QuadByteHash.p12) Ln i (Last m d Ln n h)) ∧
    (∀ Q : ℕ, TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ StepCTop m d Ln n h ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ eC) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∀ T : ℕ, QC T (¬ StepCTop m d Ln n h ·) (1 / 2 ^ eC) :=
  have p := (Bool.and_eq_true_iff.1 o).2; have ⟨u, v⟩ := Bool.and_eq_true_iff.1 p; have ⟨n, h, z⟩ := stepC_free Ln p
  ⟨n, h, stepsX Ln o (fitInst n h _ _) (lastTop Ln (partsCheck p).2), capC z, fun T => (kidQuant n u T).imp fun _ => mt (stepCTop Ln v)⟩
#print axioms imageGraded_end
end Cfg
end CompiledCircuits
