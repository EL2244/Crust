import TowerBytes.EveryRealPoint
import TowerBytes.StepHNarrowSlice
import TowerBytes.StepGCipherHash
import TowerBytes.LevelMargins
import TowerProofs.GradedSteps
/-! The end theorem: FinA, wins and FinYBase with each level at the margin that the image shows (mG, mH, mK); no cap on the number of calls. -/
set_option maxRecDepth 20000
open Classical
theorem TowerProofs.Ideal.Rare.one {Qy Ent : Type} {I : TowerProofs.Ideal Qy Ent} {R D0 Q} {b : ℝ} (h : 1 ≤ b) : I.Rare R D0 Q b := fun _ _ _ => (div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_filter_le _ _)) (by positivity)).trans h
theorem TowerProofs.Ideal.cap {Qy Ent : Type} {I : TowerProofs.Ideal Qy Ent} {R D0 Q} {r u : ℝ} (a : 1 ≤ r) (b : 0 ≤ u) (h : D0.card + Q ≤ 2 ^ 130 → I.Rare R D0 Q (r ^ 2 * (u + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) : I.Rare R D0 Q (r ^ 2 * (u + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256)) := by
  refine (le_total _ _).elim h fun c => .one (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) (le_add_of_nonneg_of_le b ?_))
  have : (2 ^ 130 : ℝ) ≤ D0.card + Q := by exact_mod_cast c
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this 2) (by norm_num)) (by positivity)); norm_num
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)}
/-- DownAA for one image -/
def DownI (i : (famA τ ρ adv).ι) (D : TShort.LgShort) : Prop := ∀ ptr pa e, (chkAt i.1 ptr pa e).Runs (GSeal.prim (· ∈ D)) true → ∃ L V, GotA i D e L V ∧ (opn i.1).claim (fun y => ((famA τ ρ adv).t i).EvBase RealK L y ∨ (opn i.1).EvC RealB V y) e
variable (τ ρ adv) in
/-- all admissible images whose seals and tops have margin x or more -/
def DownM (x : ℕ) (D : TShort.LgShort) : Prop := ∀ i : (famA τ ρ adv).ι, x ≤ mG (opn i.1) → DownI i D
/-- both worlds of step H: the cipher asked both ways, or a random function on the slice; set-up calls D0 given -/
def RareX {t : TL} (h : t.Ok) (x : ℕ) (R : t.toBt.Lg → Prop) : Prop := ∀ D0 (Q : ℕ), (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero t.π e) → ¬ (sig t.π).Col (· ∈ D0) →
  (ideal t.π (TL.hJ h)).Rare (¬ R ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + x) + 1 / 2 ^ 215) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256)) ∧ (idealG t.π).Rare (¬ R ·) D0 Q (1 ^ 2 * (Q * (1 / 2 ^ (128 + x) + 1 / 2 ^ 215) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))
theorem _root_.TowerProofs.Ideal.Rare.imp {Qy Ent : Type} {I : Ideal Qy Ent} {R R' : Finset Ent → Prop} {D0 Q b} (h : I.Rare R' D0 Q b) (i : ∀ D, R D → R' D) : I.Rare R D0 Q b :=
  Ideal.rare _ i fun A a => (Ideal.PrC_mono _ fun ω _ => I.ever_end ω A D0).trans (h _ A a)
theorem RareX.imp {t : TL} {h : t.Ok} {x R R'} (k : RareX h x R) (i : ∀ D, R D → R' D) : RareX h x R' := fun _ Q a b => (k _ Q a b).imp (·.imp fun D => mt (i D)) (·.imp fun D => mt (i D))
theorem rareX {t : TL} (h : t.Ok) {x R} (l : ∀ y, x ≤ (t.vk y).f.X) (u : x ≤ 40) (i : ∀ D, t.KnowH D → R D) : RareX h x R := fun _ _ a b =>
  ⟨Ideal.cap rho1 (by positivity) fun c => (stepHX h (fun y _ => l y) u a b c).1.imp fun D => mt (i D), Ideal.cap le_rfl (by positivity) fun c => (stepHX h (fun y _ => l y) u a b c).2.imp fun D => mt (i D)⟩
attribute [local irreducible] opn tLanes gs pinF okDisj Im.ok Im.chk Im.pre mG in
theorem downM {x D} (k : (famA τ ρ adv).KnowS (fun i => x ≤ mG (opn i.1)) D) : DownM τ ρ adv x D := fun i s _ _ ⟨_, _, _, b⟩ r => by
  obtain ⟨_, _, _, o⟩ := i.2.el.2
  obtain ⟨x, e, tr, w, u, v⟩ := k i s _ _ (fun _ => chk_ep (c := (famA τ ρ adv).M.cv i) (ok_all (okDisj_ok o).1).2.1) r
  obtain ⟨L, V, p, q⟩ := met _ o v b; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, e⟩ := e
  exact ⟨L, V, ⟨x, _, _, by rw [e], ⟨tr, w, u, rfl, rfl⟩, p⟩, q⟩
attribute [local irreducible] opn t0 gs pinF okDisj Im.ok mG Im.gd xg in
theorem lawM {x} (i : (famA τ ρ adv).ι) (s : x ≤ mG (opn i.1)) (j) : SliceQuantum.Law ((famA τ ρ adv).t i).toTL (((famA τ ρ adv).t i).gd j) ((famA τ ρ adv).s i j) x :=
  have ⟨_, _, _, o⟩ := i.2.el.2; ((ok_allX (okDisj_ok o).1).2.2.2 j).2.le (s.trans (mG_le j.2))
attribute [local irreducible] opn gs tLanes pinF okDisj Cel in
theorem downKA (i : (famA τ ρ adv).ι) {D} (k : KnowK (hkA i) D) : DownKA i D := by simpa only [DownKA, DownK, cel] using downK (I := opn i.1) (hkA i) (kp_eq _) (downList k)
attribute [local irreducible] opn gs tLanes pinF okDisj okTie Cel Im.chk Im.pre chkAt RareX cids mG mK setB in
theorem FinGraded : let F := famA τ ρ adv
    (∀ m (aL : ℕ → AdL τ ρ) row pin, okGraded (opn m) (adv m).1 (adv m).2 aL row pin = true → fdOf gB m = pin ∧ (∃ i : F.ι, i.1 = m) ∧ cids (opn m) = true ∧ setB (opn m) = true) ∧
    (∀ x Q, GSeal.ideal.Rare (¬ DownM τ ρ adv x ·) ∅ Q (Q * (1 / 2 ^ (128 + x)) + Q ^ 2 / 2 ^ 257)) ∧
    (∀ x T, QGB T (¬ DownM τ ρ adv x ·) (1 / 2 ^ (128 + x))) ∧
    ∀ i : F.ι, let I := opn i.1; let t := F.t i
      (RareX (hkA i) (mH I) (I.DownC t) ∧ RareX (hkA i) (mH I) (I.DownN t)) ∧
      (cids I = true → ∀ D0 Q, ∀ ω ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) →
        (FamilyFormats.ideal t.κ2 t.hK).Rare (¬ DownKA i ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK I)) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
      ∀ ptr pa lf ev, (I.block (I.pre ptr pa) lf ev).run gB = true →
        (∀ DK, (∀ b ∈ lf, ∀ c ∈ (I.leaf b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (FamilyFormats.prim _ (· ∈ DK)) c) → DownKA i DK → ∀ b ∈ lf, ∃ w, DecK (hkA i) DK b.1 w ∧ Cel I b.1 (itemB b.2) w) ∧
        ∀ e ∈ ev, ∀ DG, (∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) → DownI i DG → ∃ L V, GotA i DG e L V ∧
          ∀ DH, (∀ v ∈ V, ∀ c ∈ (I.cli v.1 v.2).calls Rows.E, prim t.π (· ∈ DH) c) → I.DownC t DH → ∃ L' : TLanes.Lv, L'.length ≤ V.length * I.nb ∧
            (∀ y ∈ L', ∃ v ∈ V, ∃ f J, t.Dec DH 0 f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧
            ∀ DK, (∀ y ∈ L ++ L', ∀ c < (t.lf y.1.1).KP.ncall, RealK (KeccakPrograms.gate y.2 c) → FamilyFormats.prim _ (· ∈ DK) (KeccakPrograms.gate y.2 c)) → DownKA i DK → I.claim (fun y => ∃ w, DecK (hkA i) DK y.1 w ∧ Cel I y.1 y.2 w) e := by
  refine ⟨fun m aL row pin o => have o := Bool.and_eq_true_iff.1 o; have u := okTie_all o.2; have v := FinA.1 m aL row pin u.1; ⟨v.1, v.2, o.1, u.2.1⟩, fun x Q => ((Fam.stepGX _ _ lawM).1 Q).imp fun _ => mt downM,
    fun x T => ((Fam.stepGX _ _ lawM).2 T).imp fun _ => mt downM, fun i => ?_⟩
  obtain ⟨s, _, _, _, o⟩ := i.2.el
  have u : mH (opn i.1) ≤ 40 := (min_le_right ..).trans (by omega)
  refine ⟨⟨rareX _ mH_le u fun _ => downH o, rareX _ mH_le u fun _ => downN o⟩, fun n _ _ _ a b => Ideal.cap rho1 (by positivity) fun c => (stepKX (hkA i) (nl2 _) (cids_ne n) mK_le a b c).imp fun _ => mt fun k => downKA i (know_block _ k), fun ptr pa lf ev r => ?_⟩
  obtain ⟨x, r⟩ := gd_ok (r ▸ run_runs gB _)
  refine ⟨fun DK c k b m => ?_, fun e m DG c k => (k ptr pa e ((chkAt_eq s).trans (run_of (chks_run _ _ r e m)) ▸ OP.runs_of_calls _ _ c)).imp fun L => .imp fun V g => ⟨g.1, fun DH u d => (d V).imp fun L' x => ⟨x.1, x.2.1, fun DK w k => ?_⟩⟩⟩
  · obtain ⟨W, -, a, z⟩ := k lf []; have y := Bool.and_eq_true_iff.1 (List.all_eq_true.1 x b m)
    exact (z _ (.inl ⟨b, m, of_decide_eq_true y.1, (show _ = true from y.2) ▸ OP.runs_of_calls _ _ (c b m), rfl⟩)).imp fun _ q => ⟨a _ q.1, q.2⟩
  obtain ⟨W, -, a, z⟩ := k [] (L ++ L')
  refine g.2.mono fun y q => (z y (.inr ?_)).imp fun _ q => ⟨a _ q.1, q.2⟩
  obtain ⟨l, _, p, r⟩ : ((famA τ ρ adv).t i).EvBase RealK (L ++ L') y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := x.2.2 y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (u a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact ⟨l, _, p, r.1, fun i n => w _ p i n (r.2 i n)⟩
namespace EndTheorem
variable {Ω : Type} [Fintype Ω] {i : (famA τ ρ adv).ι} {ptr : ReferenceVerifier.Tm → ℕ} {pa : Array Q → ℕ} {X Y} {g : GSeal.ideal.Ω} {h : (wH i).Ω} {k : (wK i).Ω} (f : Finds i X Y) (eg : GSeal.gv g = gB) (eh : fwd (cph _ _ h) = Rows.E) (ek : ⇑(k none) = KeccakPerm.f)
include f eg eh ek
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre Im.chk chkAt GotA Im.cli Im.leaf in
theorem core_join {x u0 v0 w0 u v w} (eu : GSeal.ideal.log g (vG i ptr pa x) u0 = u) (ev : (wH i).log h (vH i X x u) v0 = v) (ew : (wK i).log k (vK i X Y x u v) w0 = w) (r : ((opn i.1).block ((opn i.1).pre ptr pa) x.1 x.2).run gB = true)
    (z : DownI i u ∧ (opn i.1).DownC _ v ∧ DownKA i w) : let e := fun y : SliceQuantum.Ty => ∃ a, DecK (hkA i) w y.1 a ∧ Cel (opn i.1) y.1 y.2 a; (∀ b ∈ x.1, e (b.1, itemB b.2)) ∧ ∀ o ∈ x.2, (opn i.1).claim e o := by
  have cg : ∀ e ∈ x.2, ∀ c ∈ (chkAt i.1 ptr pa e).calls gB, GSeal.prim (· ∈ u) c := fun e m c n => eu ▸
    have ⟨v, s⟩ := GSeal.ideal.log_seq g _ u0 _ (List.mem_map_of_mem m); ((GSeal.up_ok g _).2 v c (eg ▸ n)).imp fun _ y => ⟨s y.1, y.2⟩
  have ch : ∀ e ∈ x.2, ∀ a ∈ (X u e).2, ∀ c ∈ ((opn i.1).cli a.1 a.2).calls Rows.E, prim _ (· ∈ v) c := fun e m a l c n => by
    subst ev; obtain ⟨v, s⟩ : ∃ v, (wH i).log h (BlakeCipher.up _ (fw ((opn i.1).cli a.1 a.2))) v ⊆ (wH i).log h (vH i X x u) v0 := (wH i).log_seq h _ v0 _ (List.mem_flatMap.2 ⟨e, m, List.mem_map_of_mem l⟩)
    rw [← eh, ← fw_calls] at n; obtain ⟨d, o, rfl⟩ := List.mem_map.1 n
    exact ((BlakeCipher.up_ok _ _ h _).2 v d o).imp fun _ y => ⟨s y.1, y.2⟩
  have ck : ∀ p ∈ _, ∀ c, seen p (k none) c → FamilyFormats.prim _ (· ∈ (wK i).log k (vK i X Y x u v) w0) c := fun p m c n =>
    have ⟨v, s⟩ := (wK i).log_seq k _ w0 _ (List.mem_map_of_mem m); ((liftK_ok _ _ p k).2 v c n).imp fun _ y => ⟨s y.1, y.2⟩
  rw [ew] at ck; clear eu ev ew
  refine ⟨((FinA.2.2.2 i).2.2 ptr pa _ _ r).1 _ (fun b m c n => ck _ (List.mem_append_left _ (List.mem_map_of_mem m)) _ (lk_seen ek _ c n)) z.2.2, fun o s => ?_⟩
  have a := And.right <| f.1 _ _ (z.1 ptr pa o ((chkAt_eq i.2.el.1).trans (run_of (chks_run _ _ (gd_ok (r ▸ run_runs gB _)).2 o s)) ▸ OP.runs_of_calls _ _ (cg o s)))
  have b := And.right <| f.2 _ _ ((z.2.1 (X u o).2).imp fun _ x => And.intro ⟨x.1, x.2.1⟩ x.2.2)
  obtain ⟨W, -, c, d⟩ := z.2.2 [] ((X u o).1 ++ Y v (X u o).2)
  refine a.mono fun y q => (d y (.inr ?_)).imp fun _ q => ⟨c _ q.1, q.2⟩
  obtain ⟨l, ln, p, r⟩ : ((famA τ ρ adv).t i).EvBase RealK (_ ++ _) y := q.elim (fun ⟨l, _, p, r⟩ => ⟨l, _, List.mem_append_left _ p, r⟩) fun ⟨a, p, r, j⟩ =>
    have ⟨l, _, p, r⟩ := b y ⟨a, p, run_of r ▸ OP.runs_of_calls _ _ (ch o s a p), j⟩; ⟨l, _, List.mem_append_right _ p, r⟩
  exact ⟨l, _, p, r.1, fun j n => ck _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, s, List.mem_flatMap.2 ⟨_, p, List.mem_map_of_mem (List.mem_range.2 n)⟩⟩)) _ ⟨_, .head _, Prod.ext rfl ((congrFun ek _).trans (r.2 j n).symm)⟩⟩
attribute [local irreducible] opn gs tLanes pinF Cel Im.pre vG vH vK DownI DownKA DownC Im.claim Im.block in
theorem winsSeal (A) (w : Wins i ptr pa X Y g h k A) : ¬ DownI i (GSeal.ideal.log g (aG i ptr pa h k A) ∅) ∨ ¬ (opn i.1).DownC _ ((wH i).log h (aH i ptr pa X g k A) ∅) ∨ ¬ DownKA i ((wK i).log k (aK i ptr pa X Y g h A) ∅) := by
  by_contra z; simp only [not_or, not_not] at z
  obtain ⟨⟨_, a⟩, ⟨_, b⟩, _, c⟩ := P3.logs GSeal.ideal (wH i) (wK i) g h k A (vG i ptr pa) (vH i X) (vK i X Y)
  exact w.2 (core_join f eg eh ek a b c w.1 z)
attribute [local irreducible] opn gs tLanes pinF Wins DownI DownKA DownC aG aH aK chkAt mG mH mK cids in
/-- FinYBase, graded. n = all calls of A and of the validators; each level is charged a budget of n or more, never a part of n -/
theorem FinYGraded (u : cids (opn i.1) = true) (s : Small i X Y) (A : Ω → _) {q N c w : ℕ}
    (d : ∀ o, P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkAt i.1 ptr pa e).Dp Any c) (A o) q) (e : ∀ j, ((opn i.1).kp j).hop.size < w ∧ (((famA τ ρ adv).t i).lf j).KP.ncall ≤ w) :
    let I := opn i.1; let n := q + (N * c + N * N * I.R.op.size + (N + N * ((N + N * I.nb) * w)) * w); ∀ nG nH nK : ℕ, n ≤ nG → nG ≤ nH → nH ≤ nK →
    (∀ o, (aG i ptr pa h k (A o)).Dp Any n ∧ (aH i ptr pa X g k (A o)).Dp Any n ∧ (aK i ptr pa X Y g h (A o)).Dp Any n) ∧
    (IH GSeal.ideal (¬ DownM τ ρ adv (mG I) ·) (fun o => GSeal.ideal.log g (aG i ptr pa h k (A o)) ∅) nG → IH (wH i) (¬ I.DownC _ ·) (fun o => (wH i).log h (aH i ptr pa X g k (A o)) ∅) nH →
      IH (wK i) (¬ DownKA i ·) (fun o => (wK i).log k (aK i ptr pa X Y g h (A o)) ∅) nK → (pr fun o => Wins i ptr pa X Y g h k (A o)) ≤
      nG * (1 / 2 ^ (128 + mG I)) + nG ^ 2 / 2 ^ 257 + (BlakeCipher.ρ ^ 2 * (nH * (1 / 2 ^ (128 + mH I) + 1 / 2 ^ 215) + 5 / 6 * nH ^ 2 / 2 ^ 256) + BlakeCipher.ρ ^ 2 * (nK * (1 / 2 ^ (128 + mK I)) + 5 / 6 * nK ^ 2 / 2 ^ 256))) := by
  intro I n nG nH nK _ _ _
  refine ⟨fun o => ?_, fun a b c => ?_⟩
  · have := calls (ptr := ptr) (pa := pa) (g := g) (h := h) (k := k) s (d o) e
    exact ⟨this.1.le (by dsimp only [n, I]; omega), this.2.1.le (by dsimp only [n, I]; omega), this.2.2.le (by dsimp only [n, I]; omega)⟩
  have F := FinGraded (τ := τ) (ρ := ρ) (adv := adv)
  have hb := ((F.2.2.2 i).1.1 ∅ nH (fun _ m => (Finset.notMem_empty _ m).elim) fun ⟨_, _, n, _⟩ => (Finset.notMem_empty _ n).elim).1
  have hc := (F.2.2.2 i).2.1 u ∅ nK k ((Ideal.mem_con _).2 fun _ m => (Finset.notMem_empty _ m).elim) fun _ m => (Finset.notMem_empty _ m).elim
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at hb hc
  exact (pr_or fun c v => (winsSeal f eg eh ek (A c) v).imp_left (mt fun z => z i le_rfl)).trans (add_le_add (a.le (F.2.1 _ nG)) ((pr_or fun _ => id).trans (add_le_add (b.le hb) (c.le hc))))
end EndTheorem
#print axioms FinGraded
#print axioms EndTheorem.winsSeal
#print axioms EndTheorem.FinYGraded
end TowerProofs.ByteImages.FTwoLanes
namespace TowerProofs
open Rows (In Out)
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
theorem Ideal.Rare.pr {Qy Ent β : Type} {I : Ideal Qy Ent} {R : Finset Ent → Prop} {Q b} (h : I.Rare R ∅ Q b) (A : OP Qy Ent β) (a : ∀ ω, (A.calls (I.ans ω)).length ≤ Q) : I.Pr (fun ω => R (I.log ω A ∅)) ≤ b :=
  (I.Pr_mono fun ω => I.ever_end ω A ∅).trans (I.PrC_empty _ ▸ h _ A a)
/-- step G with the cipher inside the hash, open both ways -/
theorem ByteImages.FTwoLanes.FinCHash {σ τ ρ W R β : Type} {adv : _ → ByteImages.ListProofImage.Ad σ × _} [Fintype W] [Fintype R] (p : W) (φ : W ≃ Out × R) {x Q : ℕ} (A : OP (In × (W ⊕ W)) W β) (a : ∀ E, (A.calls (cq E)).length ≤ Q) :
    PrU (fun E : In → Equiv.Perm W => ¬ GSeal.At (ByteImages.FTwoLanes.DownM τ ρ adv x) (fun z => (φ (E z p)).1) ((A.calls (cq E)).map (·.1.1))) ≤ Q * (1 / 2 ^ (128 + x)) + Q ^ 2 / 2 ^ 257 :=
  GSeal.cipher p φ (by positivity) (ByteImages.FTwoLanes.FinGraded.2.1 x Q).pr A a
#print axioms ByteImages.FTwoLanes.FinCHash
end TowerProofs
