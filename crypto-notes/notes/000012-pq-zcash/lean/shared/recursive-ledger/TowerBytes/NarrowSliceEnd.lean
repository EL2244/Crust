import TowerBytes.QuantumFunctionSteps
/-! The classical and quantum end theorems on the slices: step H asks its log only on the batch's narrow slice (Nar), step K only on states of zero capacity. Other calls are unconstrained (in cli, calls without the flags word are real BLAKE3). -/
set_option maxRecDepth 20000
open Classical
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum Bt Nt TLanes TL GSeal.ImagePinning Im
open Rows (In Out)
def nH (B : In × Out → Prop) (g : In × Out) : Prop := Nar g.1 → B g
theorem node_un {σ} (t : Bt) {R VT μ inv ix tv} {A : Tb → Adv σ × σ} {c d S b x B} (g : Regd t.NN VT c) (k : c.rank = 1) (e : c.fds = [d]) (o : okN R VT μ inv ix A c.ns (last c d) = true) (l : S.length = c.ns)
    (r : (sl (nodeCheck R tv S b)).Runs (nH B) true) : SlotProgramsModel.Acc B ⟨VT, tv, x⟩ t.NN c [] S :=
  acc_nar (fd := t.fd) (h := t.inj) g k (fun _ _ g => node_acc g e o l ((sl_iff _).1 r)) fun z y u m => (if_pos (show z.ct.d = LF from u.1.2.2)).mp m u
def Im.DownU (I : Im) (t : TLanes) (D : t.toBt.Lg) : Prop := ∀ V : List (List Leaf.Dg × ByteArray), ∃ L : TLanes.Lv, L.length ≤ V.length * I.nb ∧
  (∀ y ∈ L, ∃ v ∈ V, ∃ f J, t.Dec D 0 f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧ ∀ y, I.EvC (nH (prim t.π (· ∈ D))) V y → t.EvBase RealK L y
theorem Im.DownU.wide {I : Im} {t D} (h : I.DownU t D) : I.DownC t D ∧ I.DownN t D :=
  ⟨fun V => (h V).imp fun _ x => ⟨x.1, x.2.1, fun y ⟨v, m, r, q⟩ => x.2.2 y ⟨v, m, r.mono (by exact fun _ u _ => u), q⟩⟩, fun V => (h V).imp fun _ x => ⟨x.1, x.2.1, fun y ⟨v, m, r, q⟩ => x.2.2 y ⟨v, m, r.mono fun _ u n => (if_pos n).mp u, q⟩⟩⟩
variable {σ τ ρ : Type}
section
variable {I : Im} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin} (o : I.okDisj a f aL row pin = true)
include o
attribute [local irreducible] opOk okBack sym heads Im.lf FOneLane.Im.fdBatch Im.em Im.h nH in
theorem cli_un {L q B} (r : (I.cli L q).Runs (nH B) true) : (I.tLanes a f).Pass B 0 (wds L) := by
  obtain ⟨o, k⟩ := okDisj_ok o; obtain ⟨u, r⟩ := gd_ok r; have b : (I.t0 a f).bat 0 = true := decide_eq_true u.1
  have c := fun {x} (e : (decide (I.nf ≤ I.ns) || x) = true) => (Bool.or_eq_true_iff.1 e).resolve_left (by simpa using u.1)
  have h := (Im.ok_all o).2.2.1
  have := node_un (I.tLanes a f).toBt (x := 0) (TL.regd h b) rfl rfl (c (k _ (.head _))) ((wds_len L).trans u.2) r
  exact ⟨b, _, 0, fun _ _ _ _ => rfl, this⟩
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em Im.h in
theorem downU {D} (k : (I.tLanes a f).KnowH D) : I.DownU (I.tLanes a f) D := fun V => by
  refine (TShort.pool (A := fun v => v ∈ V ∧ (I.cli v.1 v.2).Runs (nH (prim (I.tLanes a f).π (· ∈ D))) true) (R := fun v l => ∀ J < v.1.length, (I.tLanes a f).EvBase RealK l (J % 2, item (wds v.1) J)) (fun _ => I.nb) (fun v r => ?_) V).imp fun L x => ⟨by simpa using x.1, x.2.1, ?_⟩
  · obtain ⟨-, l, n⟩ := (both o).1 _ _ _ r.2; obtain ⟨g, d, w⟩ := k.2 _ _ (cli_un o r.2)
    refine ⟨(List.range _).map fun J => ((J % 2, item (wds v.1) J), _), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨v, r.1, g, J, d, rfl⟩, fun _ i J m => ?_⟩
    have := w J (show _ < I.nb by omega); rw [n] at this
    exact ⟨this.1, _, i (List.mem_map_of_mem (List.mem_range.2 (by omega))), this.2⟩
  · rintro ⟨_, y⟩ ⟨v, m, r, J, e, rfl⟩
    exact (show _ = y from item_get e) ▸ x.2.2 _ (List.Subset.refl _) v m ⟨m, r⟩ J (List.getElem?_eq_some_iff.1 e).1
end
open ReferenceVerifier Leaf
variable {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)}
def DownKU (i : (famA τ ρ adv).ι) (D : ((famA τ ρ adv).t i).LgK) : Prop := ∀ lf (L : TLanes.Lv), ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK (hkA i) D w.1 w.2) ∧
  ∀ y, (opn i.1).Bare (FamilyFormats.zc (FamilyFormats.prim _ (· ∈ D))) lf y ∨ ((famA τ ρ adv).t i).EvBase (FamilyFormats.zc (FamilyFormats.prim _ (· ∈ D))) L y → ∃ w, (y.1, w) ∈ W ∧ Cel (opn i.1) y.1 y.2 w
theorem DownKU.wide {i : (famA τ ρ adv).ι} {D} (h : DownKU i D) : DownKA i D := fun lf L => (h lf L).imp fun _ x => ⟨x.1, x.2.1, fun y e => x.2.2 y
  (e.imp (fun ⟨b, m, u, r, q⟩ => ⟨b, m, u, r.mono (by exact fun _ v _ => v), q⟩) fun ⟨u, l, m, r⟩ => ⟨u, l, m, r.1, fun c n _ => r.2 c n⟩)⟩
theorem downKB {I : Im} {t : TLanes} {h : t.Ok} (k : ∀ j < 2, j < t.nL ∧ (t.lf j).KP = (I.kp j).P) {B D} (d : ∀ j < t.nL, ∀ y ln, (t.lf j).Row B y ln → ∃ w, DecK h D j w ∧ (t.lf j).Cell y w) (lf) (L : TLanes.Lv) :
    ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, DecK h D w.1 w.2) ∧ ∀ y, I.Bare B lf y ∨ t.EvBase B L y → ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w := by
  refine (TShort.pool (A := fun y : SliceQuantum.Ty => y.1 < t.nL ∧ ∃ ln, (t.lf y.1).Row B y.2 ln) (R := fun y l => ∃ w, (y.1, w) ∈ l ∧ (t.lf y.1).Cell y.2 w) (fun _ => 1)
    (fun y ⟨a, _, r⟩ => have ⟨w, u, v⟩ := d _ a _ _ r; ⟨[(_, w)], le_rfl, List.forall_mem_singleton.2 u, fun _ s => ⟨w, s (.head _), v⟩⟩) (lf.map (fun b => (b.1, itemB b.2)) ++ L.map (·.1))).imp fun W a => ⟨by simpa [Function.comp_def] using a.1, a.2.1, ?_⟩
  rintro y (⟨b, m, u, v, rfl⟩ | ⟨u, _, m, r⟩)
  exacts [a.2.2 _ (List.Subset.refl _) _ (List.mem_append_left _ (List.mem_map_of_mem m)) ⟨(k _ u).1, row_of (k _ u).2 v⟩, a.2.2 _ (List.Subset.refl _) _ (List.mem_append_right _ (List.mem_map_of_mem m)) ⟨u, _, r⟩]
attribute [local irreducible] opn gs tLanes pinF okDisj Cel in
theorem downKU (i : (famA τ ρ adv).ι) {D} (k : ∀ j u, Lf.KnowU ((hkA i).2 j u).1 D) : DownKU i D := by
  simpa only [DownKU, cel] using downKB (I := opn i.1) (h := hkA i) (D := D) (kp_eq _) fun j u y l r => (k j u y l r).imp fun _ x => ⟨⟨u, .inl x.1⟩, x.2.1⟩
attribute [local irreducible] opn gs tLanes pinF okDisj Cel Im.chk Im.pre chkAt RareX cids mG mK QGB QHB QKB in
/-- End, steps H and K (the test and step G as in the end theorem without slices); Qs = the three events against quantum calls -/
theorem FinGradedN (i : (famA τ ρ adv).ι) (c : cids (opn i.1) = true) : let I := opn i.1; let t := (famA τ ρ adv).t i
      RareX (hkA i) (mH I) (I.DownU t) ∧
      (∀ D0 Q, ∀ ω ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) →
        (FamilyFormats.ideal t.κ2 t.hK).Rare (¬ DownKU i ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK I)) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
      (∀ T, EndTheorem.Qs i T (DownM τ ρ adv (mG I)) (I.DownU t) (DownKU i)) ∧
      ∀ ptr pa lf ev, (I.block (I.pre ptr pa) lf ev).run gB = true →
        (∀ DK, (∀ b ∈ lf, ∀ c ∈ (I.leaf b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (FamilyFormats.zc (FamilyFormats.prim t.κ2 (· ∈ DK))) c) → DownKU i DK → ∀ b ∈ lf, ∃ w, DecK (hkA i) DK b.1 w ∧ Cel I b.1 (itemB b.2) w) ∧
        ∀ e ∈ ev, ∀ DG, (∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) → DownI i DG → ∃ L V, GotA i DG e L V ∧
          ∀ DH, (∀ v ∈ V, ∀ c ∈ (I.cli v.1 v.2).calls Rows.E, nH (prim t.π (· ∈ DH)) c) → I.DownU t DH → ∃ L' : TLanes.Lv, L'.length ≤ V.length * I.nb ∧
            (∀ y ∈ L', ∃ v ∈ V, ∃ f J, t.Dec DH 0 f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧
            ∀ DK, (∀ y ∈ L ++ L', ∀ c < (t.lf y.1.1).KP.ncall, RealK (KeccakPrograms.gate y.2 c) → FamilyFormats.zc (FamilyFormats.prim t.κ2 (· ∈ DK)) (KeccakPrograms.gate y.2 c)) → DownKU i DK → I.claim (fun y => ∃ w, DecK (hkA i) DK y.1 w ∧ Cel I y.1 y.2 w) e := by
  obtain ⟨s, _, _, _, o⟩ := i.2.el
  refine ⟨rareX _ mH_le ((min_le_right ..).trans (by omega)) fun _ => downU o, fun _ _ _ a b => Ideal.cap rho1 (by positivity) fun q => (stepKU (hkA i) (nl2 _) (cids_ne c) mK_le a b q).imp fun _ => mt (downKU i),
    fun T => ⟨FinGraded.2.2.1 _ T, (stepHB (hkA i) EndTheorem.n0 (fun y _ => mH_le y) (min_le_right ..)).imp fun _ => mt (downU o), (stepKUB (hkA i) (nl2 _) (cids_ne c) mK_le).imp fun _ => mt (downKU i)⟩, fun ptr pa lf ev r => ?_⟩
  obtain ⟨x, r⟩ := gd_ok (r ▸ run_runs gB _)
  refine ⟨fun DK c k b m => ?_, fun e m DG c k => (k ptr pa e ((chkAt_eq s).trans (run_of (chks_run _ _ r e m)) ▸ OP.runs_of_calls _ _ c)).imp fun L => .imp fun V g => ⟨g.1, fun DH u d => (d V).imp fun L' x => ⟨x.1, x.2.1, fun DK w k => ?_⟩⟩⟩
  · obtain ⟨W, -, a, z⟩ := k lf []; have y := Bool.and_eq_true_iff.1 (List.all_eq_true.1 x b m)
    exact (z _ (.inl ⟨b, m, of_decide_eq_true y.1, (show _ = true from y.2) ▸ OP.runs_of_calls _ _ (c b m), rfl⟩)).imp fun _ q => ⟨a _ q.1, q.2⟩
  obtain ⟨W, -, a, z⟩ := k [] (L ++ L')
  refine g.2.mono fun y q => (z y (.inr ?_)).imp fun _ q => ⟨a _ q.1, q.2⟩
  obtain ⟨l, _, p, r⟩ : ((famA τ ρ adv).t i).EvBase RealK (L ++ L') y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := x.2.2 y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (u a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact ⟨l, _, p, r.1, fun i n => w _ p i n (r.2 i n)⟩
theorem EndTheorem.Qs.imp {i : (famA τ ρ adv).ι} {T G H K G' H' K'} (q : EndTheorem.Qs i T G H K) (g : ∀ D, G D → G' D) (h : ∀ D, H D → H' D) (k : ∀ D, K D → K' D) : EndTheorem.Qs i T G' H' K' :=
  ⟨q.1.imp fun _ => mt (g _), q.2.1.imp fun _ => mt (h _), q.2.2.imp fun _ => mt (k _)⟩
namespace EndTheorem
variable {Ω : Type} [Fintype Ω] {i : (famA τ ρ adv).ι} {ptr : ReferenceVerifier.Tm → ℕ} {pa : Array Q → ℕ} {X Y} {g : GSeal.ideal.Ω} {h : (wH i).Ω} {k : (wK i).Ω} (f : Finds i X Y) (eg : GSeal.gv g = gB) (eh : fwd (cph _ _ h) = Rows.E) (ek : ⇑(k none) = KeccakPerm.f)
include f eg eh ek
attribute [local irreducible] opn gs tLanes pinF Wins DownI DownKU DownU DownKA DownC aG aH aK chkAt mG mH mK cids in
/-- FinYGraded with the events on the slices. n = all calls of A and of the validators; each level is charged a budget of n or more, never a part of n -/
theorem FinYGradedN (u : cids (opn i.1) = true) (s : Small i X Y) (A : Ω → _) {q N c w : ℕ}
    (d : ∀ o, P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkAt i.1 ptr pa e).Dp Any c) (A o) q) (e : ∀ j, ((opn i.1).kp j).hop.size < w ∧ (((famA τ ρ adv).t i).lf j).KP.ncall ≤ w) :
    let I := opn i.1; let n := q + (N * c + N * N * I.R.op.size + (N + N * ((N + N * I.nb) * w)) * w); ∀ nG nH nK : ℕ, n ≤ nG → nG ≤ nH → nH ≤ nK →
    (∀ o, (aG i ptr pa h k (A o)).Dp Any n ∧ (aH i ptr pa X g k (A o)).Dp Any n ∧ (aK i ptr pa X Y g h (A o)).Dp Any n) ∧
    (IH GSeal.ideal (¬ DownM τ ρ adv (mG I) ·) (fun o => GSeal.ideal.log g (aG i ptr pa h k (A o)) ∅) nG → IH (wH i) (¬ I.DownU _ ·) (fun o => (wH i).log h (aH i ptr pa X g k (A o)) ∅) nH →
      IH (wK i) (¬ DownKU i ·) (fun o => (wK i).log k (aK i ptr pa X Y g h (A o)) ∅) nK → (pr fun o => Wins i ptr pa X Y g h k (A o)) ≤
      nG * (1 / 2 ^ (128 + mG I)) + nG ^ 2 / 2 ^ 257 + (BlakeCipher.ρ ^ 2 * (nH * (1 / 2 ^ (128 + mH I) + 1 / 2 ^ 215) + 5 / 6 * nH ^ 2 / 2 ^ 256) + BlakeCipher.ρ ^ 2 * (nK * (1 / 2 ^ (128 + mK I)) + 5 / 6 * nK ^ 2 / 2 ^ 256))) := by
  intro I n nG nH nK _ _ _
  refine ⟨fun o => ?_, fun a b c => ?_⟩
  · have := calls (ptr := ptr) (pa := pa) (g := g) (h := h) (k := k) s (d o) e
    exact ⟨this.1.le (by dsimp only [n, I]; omega), this.2.1.le (by dsimp only [n, I]; omega), this.2.2.le (by dsimp only [n, I]; omega)⟩
  have F := FinGraded (τ := τ) (ρ := ρ) (adv := adv)
  have hb := ((FinGradedN i u).1 ∅ nH (fun _ m => (Finset.notMem_empty _ m).elim) fun ⟨_, _, n, _⟩ => (Finset.notMem_empty _ n).elim).1
  have hc := (FinGradedN i u).2.1 ∅ nK k ((Ideal.mem_con _).2 fun _ m => (Finset.notMem_empty _ m).elim) fun _ m => (Finset.notMem_empty _ m).elim
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at hb hc
  exact (pr_or fun c v => (winsSeal f eg eh ek (A c) v).imp (mt fun z => z i le_rfl) (.imp (mt fun z => z.wide.1) (mt fun z => z.wide))).trans (add_le_add (a.le (F.2.1 _ nG)) ((pr_or fun _ => id).trans (add_le_add (b.le hb) (c.le hc))))
end EndTheorem
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
attribute [local irreducible] opn gs tLanes pinF chkAt GotA Im.claim mG in
/-- FinQGImage for a whole chain of objects, of several images -/
theorem FinQGL (T x ptr pa) : QJ T (fun (Y : List ((famA τ ρ adv).ι × Ob)) D => ∀ y ∈ Y, x ≤ mG (opn y.1.1) ∧ (chkAt y.1.1 ptr pa y.2).Runs (GSeal.prim (· ∈ db ∅ D)) true)
    (fun Y D => ∀ y ∈ Y, ∃ L V, GotA y.1 (db ∅ D) y.2 L V ∧ (opn y.1.1).claim (fun z => ((famA τ ρ adv).t y.1).EvBase RealK L z ∨ (opn y.1.1).EvC RealB V z) y.2) (4 * T ^ 2 * (1 / 2 ^ (128 + x) + 2 * (T / 2 ^ 256))) :=
  (FinGraded.2.2.1 x T).2.qj fun _ _ a b y m => not_not.1 b y.1 (a y m).1 ptr pa _ (a y m).2
#print axioms FinGradedN
#print axioms EndTheorem.FinYGradedN
#print axioms FinQGL
end TowerProofs.ByteImages.FTwoLanes
