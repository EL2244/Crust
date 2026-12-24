import TowerBytes.EndTheorem
import TowerBytes.SetupLogs
/-! Fin for every advice function; the set-up logs of fdBatch and of the two cids meet Fin's premises; no glue row is dropped. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
open Rows (E)
variable {σ : Type} (τ ρ : Type) (adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF))
@[reducible] noncomputable def famA : Fam where
  ι := {m : ByteArray // AdmBase σ τ ρ m (adv m)}
  m := (·.1)
  inj := Subtype.val_injective
  sz i := i.2.el.1.trans (by norm_num)
  t i := (opn i.1).tLanes (adv i.1).1 (pinF (opn i.1) (adv i.1).2)
  s i := (opn i.1).gs (adv i.1).1 (pinF (opn i.1) (adv i.1).2)
  ok i := i.2.ok
  one _ _ _ := (gd_fd ..).trans (gd_fd ..).symm
variable {τ ρ adv} (i : (famA τ ρ adv).ι)
def GotA (D : TShort.LgShort) (e : Ob) (L : TLanes.Lv) (V : List (List Dg × ByteArray)) : Prop := ∃ (x : ((famA τ ρ adv).t i).St) (f W : _), (x.i.1, x.nt, x.L, x.ep) = (e.1, e.2.1, e.2.2.1, GSeal.ImagePinning.d32 e.2.2.2 0) ∧ (famA τ ρ adv).Dec D ⟨i, x⟩ f W ∧
  (L.length ≤ x.L.length ∧ ∀ y ∈ L, (∃ z ∈ ((famA τ ρ adv).t i).its x, ((famA τ ρ adv).s i x.i).R x.n x.L z y.1) ∧ ∃ J, y.2 = f J) ∧ V.length ≤ x.L.length ∧ ∀ v ∈ V, ∃ J, (wds v.1, v.2) = ((W J).2, (opn i.1).cutc (W J).1)
variable (τ ρ adv) in
def DownAA (D : TShort.LgShort) : Prop := ∀ (i : (famA τ ρ adv).ι) ptr pa e, (chkAt i.1 ptr pa e).Runs (GSeal.prim (· ∈ D)) true → ∃ L V, GotA i D e L V ∧ (opn i.1).claim (fun y => ((famA τ ρ adv).t i).EvBase RealK L y ∨ (opn i.1).EvC RealB V y) e
abbrev hkA : ((famA τ ρ adv).t i).Ok := ((famA τ ρ adv).ok i).1
def DownKA (D : ((famA τ ρ adv).t i).LgK) : Prop := ∀ lf (L : TLanes.Lv), ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hkA i) D w.1 w.2) ∧
  ∀ y, (opn i.1).Bare (FamilyFormats.prim _ (· ∈ D)) lf y ∨ ((famA τ ρ adv).t i).EvBase (FamilyFormats.prim _ (· ∈ D)) L y → ∃ w, (y.1, w) ∈ W ∧ Cel (opn i.1) y.1 y.2 w
omit i
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch checkRef GSeal.ImagePinning.gd Im.gd GSeal.ImagePinning.d32 cps W.pw tabP tabN Im.em wire in
theorem chk_ep {I : Im} {a : ListProofImage.Ad σ} {f ptr pa d} (o : renOk a.VT (a.μ 0) I.R.P = true) {B e c} (h : (I.chk (fun i => let q := I.pre ptr pa i; ({ q.1 with fd := d }, q.2)) e).Runs B true) : let t := I.tLanes a f
    ∃ x : t.St, (x.i.1, x.nt, x.L, x.ep) = (e.1, e.2.1, e.2.2.1, GSeal.ImagePinning.d32 e.2.2.2 0) ∧ (t.gd x.i).adm x.n x.L ∧ ∃ ρ, ∀ {γ : Type} (p : IOP _ _ _ γ) y, (cx0 1024 (t.gd x.i).tv ρ (t.Nq.stm x)).Run p ((t.gd x.i).ref ()) y → GSeal.Top B (t.Nq.at c d) x p y := by
  obtain ⟨v, w⟩ := tv_ren (t := (I.t0 a f).toNt) (fun _ => rfl) o
  unfold Im.pre at h; rw [v] at h
  obtain ⟨u, h⟩ := gd_ok h
  let x : (I.tLanes a f).St := ⟨⟨e.1, u.1⟩, GSeal.ImagePinning.d32 e.2.2.2 0, _, _, _, u.2.1⟩
  refine ⟨x, rfl, u.2.2.1, checkRef_ok (N := (I.tLanes a f).Nq.at c d) (x := x) (fun _ r => ?_) h⟩
  dsimp only at r; split at r; swap; exact test_ok (lift_ok _) r
  exact (show (I.gd (I.t0 a f).tv e.1).tv = (I.t0 a f).tv by unfold Im.gd; dsimp only; split_ifs <;> first | rfl | tauto).symm ▸ test_ok w r
attribute [local irreducible] opn tLanes gs pinF okDisj Im.ok Im.chk Im.pre in
theorem downAA {D} (k : (famA τ ρ adv).Know D) : DownAA τ ρ adv D := fun i _ _ ⟨_, _, _, b⟩ r => by
  obtain ⟨_, _, _, o⟩ := i.2.el.2
  obtain ⟨x, e, tr, w, u, v⟩ := k i _ _ (fun _ => chk_ep (c := (famA τ ρ adv).M.cv i) (ok_all (okDisj_ok o).1).2.1) r
  obtain ⟨L, V, p, q⟩ := met _ o v b; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, e⟩ := e
  exact ⟨L, V, ⟨x, _, _, by rw [e], ⟨tr, w, u, rfl, rfl⟩, p⟩, q⟩
attribute [local irreducible] opn gs tLanes pinF okDisj Cel Im.chk Im.pre chkAt in
/-- End, for every choice of advice: the extractors are those of the advice that was tested -/
theorem FinA : let F := famA τ ρ adv
    (∀ m (aL : ℕ → AdL τ ρ) row pin, okBase (opn m) (adv m).1 (adv m).2 aL row pin = true → fdOf gB m = pin ∧ ∃ i : F.ι, i.1 = m) ∧
    (∀ Q, GSeal.ideal.Rare (¬ DownAA τ ρ adv ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257)) ∧
    (∀ (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] (T : ℕ), QG Hs T (¬ DownAA τ ρ adv ·) (8 * T ^ 2 * (1 / 2 ^ 132 + T / 2 ^ 256))) ∧
    ∀ i : F.ι, let I := opn i.1; let t := F.t i
      (∀ D0 Q, (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) → ¬ (sig t.π).Col (· ∈ D0) → D0.card + Q ≤ 2 ^ 130 →
        (ideal t.π (TL.hJ (hkA i))).Rare (¬ I.DownC t ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
      (∀ D0 Q, ∀ ω ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) → D0.card + Q ≤ 2 ^ 130 →
        (FamilyFormats.ideal t.κ2 t.hK).Rare (¬ DownKA i ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
      ∀ ptr pa lf ev, (I.block (I.pre ptr pa) lf ev).run gB = true →
        (∀ DK, (∀ b ∈ lf, ∀ c ∈ (I.leaf b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (FamilyFormats.prim _ (· ∈ DK)) c) → DownKA i DK → ∀ b ∈ lf, ∃ w, DecK (hkA i) DK b.1 w ∧ Cel I b.1 (itemB b.2) w) ∧
        ∀ e ∈ ev, ∀ DG, (∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) → DownAA τ ρ adv DG → ∃ L V, GotA i DG e L V ∧
          ∀ DH, (∀ v ∈ V, ∀ c ∈ (I.cli v.1 v.2).calls Rows.E, prim t.π (· ∈ DH) c) → I.DownC t DH → ∃ L' : TLanes.Lv, L'.length ≤ V.length * I.nb ∧
            (∀ y ∈ L', ∃ v ∈ V, ∃ f J, t.Dec DH 0 f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧
            ∀ DK, (∀ y ∈ L ++ L', ∀ c < (t.lf y.1.1).KP.ncall, RealK (KeccakPrograms.gate y.2 c) → FamilyFormats.prim _ (· ∈ DK) (KeccakPrograms.gate y.2 c)) → DownKA i DK → I.claim (fun y => ∃ w, DecK (hkA i) DK y.1 w ∧ Cel I y.1 y.2 w) e := by
  refine ⟨fun m aL row pin o => ⟨(finBytes (Bool.and_eq_true_iff.1 o).2).1, ⟨m, aL, row, pin, o⟩, rfl⟩, fun Q => Ideal.rare _ (fun _ => mt downAA) fun A a => Ideal.PrC_empty .. ▸ Fam.stepG _ A a,
    fun _ _ _ _ => Fam.qg _ fun _ => mt downAA, fun i => ?_⟩
  obtain ⟨s, _, _, _, o⟩ := i.2.el
  refine ⟨fun _ _ a b c => Ideal.rare _ (fun _ => mt (downH o)) (stepH0 (hkA i) a b c), fun _ _ _ a b c => Ideal.rare _ (fun _ => mt fun k => ?_) (stepKb (hkA i) (nl2 _) a b c), fun ptr pa lf ev r => ?_⟩
  · simpa only [DownKA, DownK, cel] using downK (I := opn i.1) (hkA i) (kp_eq _) (downList k)
  obtain ⟨x, r⟩ := gd_ok (r ▸ run_runs gB _)
  refine ⟨fun DK c k b m => ?_, fun e m DG c k => (k i ptr pa e ((chkAt_eq s).trans (run_of (chks_run _ _ r e m)) ▸ OP.runs_of_calls _ _ c)).imp fun L => .imp fun V g => ⟨g.1, fun DH u d => (d V).imp fun L' x => ⟨x.1, x.2.1, fun DK w k => ?_⟩⟩⟩
  · obtain ⟨W, -, a, z⟩ := k lf []; have y := Bool.and_eq_true_iff.1 (List.all_eq_true.1 x b m)
    exact (z _ (.inl ⟨b, m, of_decide_eq_true y.1, (show _ = true from y.2) ▸ OP.runs_of_calls _ _ (c b m), rfl⟩)).imp fun _ q => ⟨a _ q.1, q.2⟩
  obtain ⟨W, -, a, z⟩ := k [] (L ++ L')
  refine g.2.mono fun y q => (z y (.inr ?_)).imp fun _ q => ⟨a _ q.1, q.2⟩
  obtain ⟨l, _, p, r⟩ : ((famA τ ρ adv).t i).EvBase RealK (L ++ L') y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := x.2.2 y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (u a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact ⟨l, _, p, r.1, fun i n => w _ p i n (r.2 i n)⟩
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em in
theorem fd_eq {I : Im} {a : ListProofImage.Ad σ} {f} : (I.tLanes a f).fd 0 = I.fdBatch := rfl
attribute [local irreducible] nlOf KeccakPrograms.ByteWires.cid shpLane sec cidP in
theorem lf_pin {I : Im} {a : ListProofImage.Ad σ} {f j} (l : j < 2) : let y := (I.tLanes a (pinF I f)).lf j; let s := (cdP I j).run KeccakPerm.kL
    y.cid = ⟨s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0⟩ ∧ y.nl.NI = (nlOf (shpLane I.m j) (sec I.m (7 + 11 * j))).NI ∧ y.pm = id := by rw [cdP, cidP_run, lf_eq, min_eq_left (by omega)]; exact ⟨rfl, rfl, rfl⟩
attribute [local irreducible] opn tLanes gs pinF Cel fdBatchP cdP nlOf in
/-- the premises on D0 are met by logs in which fdBatch and both cids are computed; Cel holds every glue row of the file -/
theorem setUp (i : (famA τ ρ adv).ι) (h : setB (opn i.1) = true) : let I := opn i.1; let t := (famA τ ρ adv).t i
    (∃ D0, (∃ ω, ω ∈ (ideal t.π (TL.hJ (hkA i))).con D0) ∧ D0.card ≤ 2 ^ 32 ∧ (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) ∧ ¬ (sig t.π).Col (· ∈ D0) ∧ ∃ y, (fdBatchP I).Runs (prim t.π (· ∈ D0)) y ∧ t.fd 0 = (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)) ∧
    (∃ D0, (∃ ω, ω ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0) ∧ D0.card ≤ 2 ^ 32 ∧ (∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) ∧ ∀ j < 2, ∃ s, (cdP I j).Runs (KeccakPrograms.ByteWires.onL (FamilyFormats.prim t.κ2 (· ∈ D0))) s ∧ (t.lf j).cid = ⟨s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0⟩) ∧
    ∀ j < 2, ∀ y w, Cel I j y w → ∀ n, (CellTableRel.glue n ((t.lf j).nl.G id)).Sat w := by
  intro I t
  obtain ⟨a, b, n3⟩ := setB_ok I h
  refine ⟨fd_eq (I := I) ▸ a _ _, (b _ _ rfl).imp fun _ x => ⟨x.1, x.2.1, x.2.2.1, fun j l => ⟨_, x.2.2.2 j l, (lf_pin l).1⟩⟩, fun j l y w u => ?_⟩
  · obtain ⟨⟨g1, -, g3⟩, -⟩ := ((hkA i).2 j (nl2 I ▸ l)).1.glue
    have v : (t.lf j).nl.NI ≤ 13 ∧ (t.lf j).pm = id := ⟨(lf_pin l).2.1.trans_le (n3 j l), (lf_pin l).2.2⟩
    rw [← cel (a := (adv i.1).1) (f := (adv i.1).2)] at u
    have u2 : (CellTableRel.glue Lf.gn ((t.lf j).nl.G (t.lf j).pm)).Sat w := u.1.2.2
    rw [v.2] at u2
    refine Lf.glue_ext (fun k s J z => List.flatMap_eq_nil_iff.2 fun q a => if_neg fun c => ?_) u2
    have p := (g3 q a).2.2.2.1.trans_le (Nat.pow_le_pow_right two_pos v.1); have c := c.2.2
    split at c; swap; exact absurd (c ▸ z) (not_le.mpr p)
    change 2 ^ 13 ≤ _ at z; rw [← Nat.add_sub_cancel' (g1.trans v.1), pow_add] at p z
    exact (c ▸ Nat.div_lt_of_lt_mul p).not_ge ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by rwa [Nat.mul_comm]))
#print axioms FinA
#print axioms setUp
end TowerProofs.ByteImages.FTwoLanes
