import TowerBytes.StepChainOnBytes
import TowerBytes.StepGAllImages
import TowerProofs.SetupSteps
import TowerProofs.RunBounds
/-! The end theorem. All images that pass one test; FD by calls; every moment of a run; set-up calls given; from a block that passes under the real functions down to witnesses of the two cell circuits. -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable (σ τ ρ : Type) (I : Im)
/-- all blocks of the circuit, in place: what stands in Cell is read from the image -/
def pinF (f : ℕ → AdF) (j : ℕ) : AdF := { f j with pm := id, inst := id, zb := 0, cap := (nlOf (shpLane I.m j) (sec I.m (7 + 11 * j))).NB }
/-- lane j's circuit holds on w with real BLAKE3 blocks and shows the item y -/
def Cel (j : ℕ) : Dg → (ℕ → TowerField.K) → Prop := (I.lf (pinF I fun _ => ⟨[], .empty, 0, 0, 0, [], fun _ _ => 0, id, id, 0, 0⟩) (min j 1)).norm.Cell
variable {σ τ ρ} in
/-- The test: the pin is its one parameter -/
def okBase (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (pin : Rows.D) : Bool := I.m.size < 2 ^ 37 && I.okDisj a (pinF I f) aL row pin
def AdmBase (m : ByteArray) (z : ListProofImage.Ad σ × (ℕ → AdF)) : Prop := ∃ (aL : ℕ → AdL τ ρ) (row pin : _), okBase (opn m) z.1 z.2 aL row pin = true
variable {σ τ ρ} in
theorem AdmBase.el {m z} (h : AdmBase σ τ ρ m z) : m.size < 2 ^ 37 ∧ ∃ (aL : ℕ → AdL τ ρ) (row pin : _), (opn m).okDisj z.1 (pinF (opn m) z.2) aL row pin = true :=
  have ⟨a, b, c, o⟩ := h; have o := Bool.and_eq_true_iff.1 o; ⟨of_decide_eq_true o.1, a, b, c, o.2⟩
variable {σ τ ρ} in
attribute [local irreducible] opn t0 gs okDisj Im.ok pinF OkLink in
theorem AdmBase.ok {m z} (h : AdmBase σ τ ρ m z) : ((opn m).tLanes z.1 (pinF (opn m) z.2)).OkLink ((opn m).gs z.1 (pinF (opn m) z.2)) := have ⟨_, _, _, o⟩ := h.el.2; (ok_all (okDisj_ok o).1).2.2
/-- the admissible images -/
@[reducible] noncomputable def fam : Fam where
  ι := {m : ByteArray // ∃ z, AdmBase σ τ ρ m z}
  m := (·.1)
  inj := Subtype.val_injective
  sz i := i.2.choose_spec.el.1.trans (by norm_num)
  t i := (opn i.1).tLanes i.2.choose.1 (pinF (opn i.1) i.2.choose.2)
  s i := (opn i.1).gs i.2.choose.1 (pinF (opn i.1) i.2.choose.2)
  ok i := i.2.choose_spec.ok
  one _ _ _ := (gd_fd ..).trans (gd_fd ..).symm
variable {σ τ ρ}
/-- f, W = lanes and clients that the extractor reads behind x in the log D -/
def _root_.TowerProofs.SliceQuantum.Fam.Dec (F : Fam) (D : TShort.LgShort) (x : F.M.X) (f : ℕ → ℕ → TowerField.K) (W : ℕ → Md) : Prop := ∃ tr o, F.M.fmt.Acc (· ∈ D) x (F.M.ver F.p x) [] tr ⟨x, o⟩ ∧
  let T := (F.t x.1).Nq.ins x.2 (F.M.fmt.tabs (· ∈ D) x tr); f = (F.s x.1 x.2.i).lv T o ∧ W = (F.s x.1 x.2.i).md x.2.n x.2.L T o
variable (i : (fam σ τ ρ).ι)
/-- L = lane tables decoded from the object e if it is a seal, V = batches on bytes cut from its clients if it is a top -/
def Got (D : TShort.LgShort) (e : Ob) (L : TLanes.Lv) (V : List (List Dg × ByteArray)) : Prop := ∃ (x : ((fam σ τ ρ).t i).St) (f W : _), (x.i.1, x.nt, x.L) = (e.1, e.2.1, e.2.2.1) ∧ (fam σ τ ρ).Dec D ⟨i, x⟩ f W ∧
  (L.length ≤ x.L.length ∧ ∀ y ∈ L, (∃ z ∈ ((fam σ τ ρ).t i).its x, ((fam σ τ ρ).s i x.i).R x.n x.L z y.1) ∧ ∃ J, y.2 = f J) ∧ V.length ≤ x.L.length ∧ ∀ v ∈ V, ∃ J, (wds v.1, v.2) = ((W J).2, (opn i.1).cutc (W J).1)
variable (σ τ ρ) in
/-- any image, opened by calls in D; any seal or top that passes under the digest so found -/
def DownAImage (D : TShort.LgShort) : Prop := ∀ (i : (fam σ τ ρ).ι) ptr pa e, (chkAt i.1 ptr pa e).Runs (GSeal.prim (· ∈ D)) true → ∃ L V, Got i D e L V ∧ (opn i.1).claim (fun y => ((fam σ τ ρ).t i).EvBase RealK L y ∨ (opn i.1).EvC RealB V y) e
abbrev hk : ((fam σ τ ρ).t i).Ok := ((fam σ τ ρ).ok i).1
/-- leaves on bytes and lane tables that pass on D decode to witnesses -/
def DownKLeaf (D : ((fam σ τ ρ).t i).LgK) : Prop := ∀ lf (L : TLanes.Lv), ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hk i) D w.1 w.2) ∧
  ∀ y, (opn i.1).Bare (FamilyFormats.prim _ (· ∈ D)) lf y ∨ ((fam σ τ ρ).t i).EvBase (FamilyFormats.prim _ (· ∈ D)) L y → ∃ w, (y.1, w) ∈ W ∧ Cel (opn i.1) y.1 y.2 w
theorem cell_eq {l l' : Lf} (a : l.nl = l'.nl) (b : l.pm = l'.pm) (c : l.inst = l'.inst) (d : l.zb = l'.zb) (e : l.cap = l'.cap) : l.norm.Cell = l'.norm.Cell := by cases l; cases l'; cases a; cases b; cases c; cases d; cases e; rfl
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em in
theorem lf_eq {a : ListProofImage.Ad σ} {f} : ∀ j, (I.tLanes a f).lf j = (I.lf f (min j 1)).norm | 0 => rfl | j + 1 => by rw [min_eq_right (by omega)]; rfl
attribute [local irreducible] nlOf KeccakPrograms.ByteWires.cid shpLane sec in
theorem cel {a : ListProofImage.Ad σ} {f} (j) : ((I.tLanes a (pinF I f)).lf j).Cell = Cel I j := by rw [lf_eq]; exact cell_eq rfl rfl rfl rfl rfl
theorem nl2 {a : ListProofImage.Ad σ} {f} : (I.tLanes a f).nL = 2 := rfl
theorem kp_eq {a : ListProofImage.Ad σ} {f} : ∀ j < 2, j < (I.tLanes a f).nL ∧ ((I.tLanes a f).lf j).KP = (I.kp j).P := fun j l => ⟨l, by rw [lf_eq, min_eq_left (by omega)]; rfl⟩
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em Im.h gs in
theorem met {a : ListProofImage.Ad σ} {f aL row pin} (o : I.okDisj (τ := τ) (ρ := ρ) a f aL row pin = true) {x : (I.tLanes a f).St} {g W} (k : FitLanes _ ((I.tLanes a f).gd x.i) (I.gs a f x.i) x.n x.L g W) (b) : ∃ (L : TLanes.Lv) (V : List _),
    ((L.length ≤ x.L.length ∧ ∀ y ∈ L, (∃ z ∈ (I.tLanes a f).its x, (I.gs a f x.i).R x.n x.L z y.1) ∧ ∃ J, y.2 = g J) ∧ V.length ≤ x.L.length ∧ ∀ v ∈ V, ∃ J, (wds v.1, v.2) = ((W J).2, I.cutc (W J).1)) ∧
    I.claim (fun y => (I.tLanes a f).EvBase RealK L y ∨ I.EvC RealB V y) (x.i, x.nt, x.L, b) := by
  have n : (((I.tLanes a f).its x).map fun _ => 1).sum ≤ x.L.length := by rw [List.map_const', List.sum_replicate]; simp [TLanes.its, GD.its]
  choose u r k using k
  obtain ⟨L, a1, a2, a3⟩ := TShort.pool (A := fun y => ∃ m J, (u y m).1 < (I.tLanes a f).nL ∧ ((I.tLanes a f).lf (u y m).1).Row RealK (u y m).2 (g J)) (P := fun y : SliceQuantum.Ty × _ => (∃ z ∈ (I.tLanes a f).its x, (I.gs a f x.i).R x.n x.L z y.1) ∧ ∃ J, y.2 = g J)
    (R := fun y l => ∀ m, (I.tLanes a f).EvBase RealK l (u y m)) (fun _ => 1) (fun y ⟨m, J, v, w⟩ => ⟨[(_, _)], le_rfl, List.forall_mem_singleton.2 ⟨⟨_, m, r _ m⟩, J, rfl⟩, fun _ s _ => ⟨v, _, s (.head _), w⟩⟩) ((I.tLanes a f).its x)
  obtain ⟨V, b1, b2, b3⟩ := TShort.pool (A := fun y => ∃ m J, (I.gs a f x.i).Mid RealB (W J) ∧ (I.tLanes a f).Cov ((I.tLanes a f).gd x.i).ch (W J).2 (u y m)) (P := fun v : List Dg × ByteArray => ∃ J, (wds v.1, v.2) = ((W J).2, I.cutc (W J).1))
    (R := fun y l => ∀ m, I.EvC RealB l (u y m)) (fun _ => 1) (fun y ⟨m, J, v, j, c, e⟩ => by
      obtain ⟨L, q, r⟩ := (both o).2 _ _ _ v; have w := ((both o).1 _ _ _ r).2
      have : j < L.length := by change _ < I.nb at c; omega
      exact ⟨[(L, _)], le_rfl, List.forall_mem_singleton.2 ⟨J, Prod.ext q rfl⟩, fun l s _ => e ▸ ⟨_, s (.head _), r, j, by rw [← q, item_get (List.getElem?_eq_getElem this), List.getElem?_eq_getElem], w.2 ▸ rfl⟩⟩) ((I.tLanes a f).its x)
  exact ⟨L, V, ⟨⟨a1.trans n, a2⟩, b1.trans n, b2⟩, cl_claim fun y m => ⟨_, r y m, (k y m).imp (fun ⟨v, J, w⟩ => a3 _ (List.Subset.refl _) y m ⟨m, J, v, w⟩ m) fun ⟨J, _, w⟩ => b3 _ (List.Subset.refl _) y m ⟨m, J, w⟩ m⟩⟩
attribute [local irreducible] opn tLanes gs pinF okDisj Im.ok Im.chk Im.pre in
theorem downAFam {D} (k : (fam σ τ ρ).Know D) : DownAImage σ τ ρ D := fun i _ _ ⟨_, _, _, b⟩ r => by
  obtain ⟨_, _, _, o⟩ := i.2.choose_spec.el.2
  obtain ⟨x, e, tr, w, u, v⟩ := k i _ _ (fun _ => chk_at (c := (fam σ τ ρ).M.cv i) (ok_all (okDisj_ok o).1).2.1) r
  obtain ⟨L, V, p, q⟩ := met _ o v b; cases e
  exact ⟨L, V, ⟨x, _, _, rfl, ⟨tr, w, u, rfl, rfl⟩, p⟩, q⟩
theorem chks_run {G p} : ∀ l, (I.chks p l).Runs G true → ∀ e ∈ l, (I.chk p e).Runs G true
  | [], _ => nofun
  | e :: l, r => by obtain ⟨_, a, b⟩ := OP.runs_bind.1 r; obtain ⟨rfl, b⟩ := gd_ok b; exact List.forall_mem_cons.2 ⟨a, chks_run l b⟩
theorem chkAt_eq {m ptr pa e} (s : m.size < 2 ^ 37) : (chkAt m ptr pa e).run gB = ((opn m).chk ((opn m).pre ptr pa) e).run gB := by
  unfold chkAt; dsimp only; rw [fdP_eq s]
  have u : ∀ i, ((opn m).pre ptr pa i).1.fd = fdOf gB m := fun i => gd_fd (opn m) _ i
  generalize (opn m).pre ptr pa = p at *
  rw [show (fun i => (({ (p i).1 with fd := fdOf gB m } : GD 1), (p i).2)) = p from funext fun i => by rw [← u i]]
attribute [local irreducible] opn gs tLanes pinF okDisj Cel Im.chk Im.pre chkAt in
theorem Fin : let F := fam σ τ ρ
    (∀ m a f (aL : ℕ → AdL τ ρ) row pin, okBase (σ := σ) (opn m) a f aL row pin = true → fdOf gB m = pin ∧ ∃ i : F.ι, i.1 = m) ∧
    (∀ Q, GSeal.ideal.Rare (¬ DownAImage σ τ ρ ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257)) ∧
    (∀ (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] (T : ℕ), QG Hs T (¬ DownAImage σ τ ρ ·) (8 * T ^ 2 * (1 / 2 ^ 132 + T / 2 ^ 256))) ∧
    ∀ i : F.ι, let I := opn i.1; let t := F.t i
      (∀ D0 Q, (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) → ¬ (sig t.π).Col (· ∈ D0) → D0.card + Q ≤ 2 ^ 130 →
        (ideal t.π (TL.hJ (hk i))).Rare (¬ I.DownC t ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 215) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
      (∀ D0 Q, ∀ ω ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) → D0.card + Q ≤ 2 ^ 130 →
        (FamilyFormats.ideal t.κ2 t.hK).Rare (¬ DownKLeaf i ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ 132 + 1 / 2 ^ 132) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
      ∀ ptr pa lf ev, (I.block (I.pre ptr pa) lf ev).run gB = true →
        (∀ DK, (∀ b ∈ lf, ∀ c ∈ (I.leaf b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (FamilyFormats.prim _ (· ∈ DK)) c) → DownKLeaf i DK → ∀ b ∈ lf, ∃ w, DecK (hk i) DK b.1 w ∧ Cel I b.1 (itemB b.2) w) ∧
        ∀ e ∈ ev, ∀ DG, (∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) → DownAImage σ τ ρ DG → ∃ L V, Got i DG e L V ∧
          ∀ DH, (∀ v ∈ V, ∀ c ∈ (I.cli v.1 v.2).calls Rows.E, prim t.π (· ∈ DH) c) → I.DownC t DH → ∃ L' : TLanes.Lv, L'.length ≤ V.length * I.nb ∧
            (∀ y ∈ L', ∃ v ∈ V, ∃ f J, t.Dec DH 0 f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧
            ∀ DK, (∀ y ∈ L ++ L', ∀ c < (t.lf y.1.1).KP.ncall, RealK (KeccakPrograms.gate y.2 c) → FamilyFormats.prim _ (· ∈ DK) (KeccakPrograms.gate y.2 c)) → DownKLeaf i DK → I.claim (fun y => ∃ w, DecK (hk i) DK y.1 w ∧ Cel I y.1 y.2 w) e := by
  refine ⟨fun m a f aL row pin o => ⟨(finBytes (Bool.and_eq_true_iff.1 o).2).1, ⟨m, (a, f), aL, row, pin, o⟩, rfl⟩, fun Q => Ideal.rare _ (fun _ => mt downAFam) fun A a => Ideal.PrC_empty .. ▸ Fam.stepG _ A a,
    fun _ _ _ _ => Fam.qg _ fun _ => mt downAFam, fun i => ?_⟩
  obtain ⟨s, _, _, _, o⟩ := i.2.choose_spec.el
  refine ⟨fun _ _ a b c => Ideal.rare _ (fun _ => mt (downH o)) (stepH0 (hk i) a b c), fun _ _ _ a b c => Ideal.rare _ (fun _ => mt fun k => ?_) (stepKb (hk i) (nl2 _) a b c), fun ptr pa lf ev r => ?_⟩
  · simpa only [DownKLeaf, DownK, cel] using downK (I := opn i.1) (hk i) (kp_eq _) (downList k)
  obtain ⟨x, r⟩ := gd_ok (r ▸ run_runs gB _)
  refine ⟨fun DK c k b m => ?_, fun e m DG c k => (k i ptr pa e ((chkAt_eq s).trans (run_of (chks_run _ _ r e m)) ▸ OP.runs_of_calls _ _ c)).imp fun L => .imp fun V g => ⟨g.1, fun DH u d => (d V).imp fun L' x => ⟨x.1, x.2.1, fun DK w k => ?_⟩⟩⟩
  · obtain ⟨W, -, a, z⟩ := k lf []; have y := Bool.and_eq_true_iff.1 (List.all_eq_true.1 x b m)
    exact (z _ (.inl ⟨b, m, of_decide_eq_true y.1, (show _ = true from y.2) ▸ OP.runs_of_calls _ _ (c b m), rfl⟩)).imp fun _ q => ⟨a _ q.1, q.2⟩
  obtain ⟨W, -, a, z⟩ := k [] (L ++ L')
  refine g.2.mono fun y q => (z y (.inr ?_)).imp fun _ q => ⟨a _ q.1, q.2⟩
  obtain ⟨l, _, p, r⟩ : ((fam σ τ ρ).t i).EvBase RealK (L ++ L') y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := x.2.2 y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (u a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact ⟨l, _, p, r.1, fun i n => w _ p i n (r.2 i n)⟩
#print axioms Fin
end TowerProofs.ByteImages.FTwoLanes
