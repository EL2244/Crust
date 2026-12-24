import TowerBytes.ImageHeader
import TowerBytes.LevelMarginEnd
/-! The end theorem: two steps, from a block of masked seals and bare leaves down to witnesses of the two cell circuits; V's witness holds a listed anchor in its K words. -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace TowerProofs.ByteImages.FTwoLanes
open SlotProgramsModel SliceQuantum ReferenceVerifier GSeal.ImagePinning Leaf TL
open Bt (RealK)
instance (f L p) : Decidable (VO.Cm f L p) := by unfold VO.Cm; infer_instance
instance (s : Vs) : Decidable s.NumJ := by unfold Vs.NumJ; infer_instance
def coreJ (s : Vs) (ps : Array (Option ℕ)) : List Bool := let k := s.k; let f := k.f
  [k.schedB, decide (f.X ≤ 12 ∧ f.gg + 3 + k.NRB ≤ 32 ∧ f.neu ≤ f.nU ∧ f.gg + 1 ≤ f.LN ∧ f.ns = k.ni * 2 ^ (f.gg + 4) ∧ 0 < f.neu ∧ k.LC ≤ 16 ∧ 0 < k.P.az.length), decide s.NumJ, decide s.Bd, ps.all (·.all (· < 2 ^ s.PB))]
attribute [local irreducible] Vk.schedB in
theorem coreJ_of {s : Vs} {ps} (e : s.PS = (ps.getD · none)) (cb : s.k.f.CB = cbQ) (h : (coreJ s ps).all id = true) : s.CoreJ := by
  simp only [coreJ, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, and_true] at h
  obtain ⟨b, d, n, o, p⟩ := h
  refine ⟨⟨cb, Vk.sched_of _ b, d⟩, n, o, fun i y u => ?_⟩
  rw [e, Option.mem_def] at u; dsimp only at u; rw [Array.getD_eq_getD_getElem?] at u
  cases v : ps[i]? <;> rw [v] at u <;> cases u
  simpa using Array.all_eq_true_iff_forall_mem.mp p _ (Array.mem_of_getElem? v)
abbrev Crt := ℕ → (LvC ⊕ UdC) × List LvC
namespace Im
variable (I : Im) (f : ℕ → AdF) (c : Crt)
def cX (i : ℕ) (s : Vs) : (VO.Lu × LvC) × (VO.Lu × LvC) × (VO.Lu × LvC) × List (VO.Lu × LvC) := let l := I.lX i s; let c := c i
  ((l.1, c.1.getLeft?.getD c0), (l.2.1, c.2.headD c0), (l.2.2.2, c.2.getLastD c0), l.2.2.1.zipIdx.map fun x => (x.1, c.2.getD (x.2 + 1) c0))
noncomputable def gsX (i : ℕ) : GS := let t := I.tX f; let s := I.vX i; let l := I.cX c i s; t.sealX I.la (t.em 0) s l.1 l.2.1 l.2.2.1 l.2.2.2
def fmtX (t : TL) (i : ℕ) : Bool := let s := I.vX i; let l := I.cX c i s; let k := s.k
  (coreJ s I.z.get.1).all id && decide ((VO.Cm k.f l.1.1 l.1.2 ∧ l.1.1.nv = k.f.LN + 9 ∧ VO.Cs k.f l.2.2.1.1 l.2.2.1.2) ∧ VO.Up k.f l.2.2.1.1 l.1.1 (l.2.1 :: l.2.2.2)) &&
  decide (t.Un { twoIn k with P := k.P.cut (k.P.n0 I.la) } id (t.em 0) ∧ k.ni = 3 ∧ k.f.ns = 3 * 2 ^ (k.f.gg + 4) ∧ (t.em 0 0).c0 = 0 ∧ 0 < (t.lf 0).KP.ncall)
def cdSeal (j : ℕ) := cidP (I.shpX j) (sec I.m (6 + 11 * j)) (sec I.m (7 + 11 * j))
/-- the calls that make the two cids are off the slice and distinct -/
def setSeal : Bool := let u := (I.cdSeal 0).callT KeccakPerm.kL ((I.cdSeal 1).callT KeccakPerm.kL [])
  (u.all fun c => (c.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8 = 0 ∨ 4 < (c.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8) && asc ((u.map fun c => ky fun i => c.1.getD i 0).mergeSort Nat.ble) && asc ((u.map fun c => ky fun i => c.2.getD i 0).mergeSort Nat.ble) && decide (u.length ≤ 2 ^ 32)
variable {τ ρ : Type} (aL : ℕ → AdL τ ρ)
def partsX (t : TL) : List (Unit → Bool) := (fun _ => I.lfB && (I.setSeal && decide (((t.lf 0).nl.NI ≤ 13 ∧ (t.lf 1).nl.NI ≤ 13) ∧ (t.lf 0).cid ≠ (t.lf 1).cid))) :: t.parts ⟨fun _ => (0, 0), 0, fun _ => 0, fun _ _ => #[]⟩ aL ++ (List.range I.nf).map fun i _ => I.fmtX c t i
/-- The test: the pin is its one parameter -/
def okX (pin : Rows.D) : Bool := (I.fd = pin ∧ I.m.size < 2 ^ 37) && I.hdSeal && tasks (I.partsX c aL (I.tX f))
/-- lane j's circuit holds on w with real BLAKE3 blocks and shows the item y -/
def CelX (j : ℕ) : Dg → (ℕ → TowerField.K) → Prop := (I.lfX (fun _ => ⟨[], .empty, 0, 0, 0, [], fun _ _ => 0, id, id, 0, 0⟩) (min j 1)).norm.Cell
end Im
open Im
variable {τ ρ : Type} {f : ℕ → AdF} {c : Crt} {aL : ℕ → AdL τ ρ}
attribute [local irreducible] hdSeal TL.parts coreJ setSeal Un TL.Ok KeccakPrograms.Prog.lfOk KeccakPrograms.Prog.bdOk sealX tabD Vs.tvX Vs.refX lX lfX VO.Cm VO.Cs VO.Up sec KeccakPrograms.ByteWires.parse places fdOf pg FitX in
theorem okX_all {m pin} (o : (opn m).okX f c aL pin = true) : let I := opn m; let t := I.tX f; (fdOf gB m = pin ∧ m.size < 2 ^ 37) ∧ (I.setSeal ∧ ((t.lf 0).nl.NI ≤ 13 ∧ (t.lf 1).nl.NI ≤ 13) ∧ (t.lf 0).cid ≠ (t.lf 1).cid) ∧ t.Ok ∧ ∀ i < I.nf, (SliceQuantum.Law t (I.gdX i) (I.gsX f c i) ∧ 4 ≤ I.su i 2) ∧
    ∀ n l, (I.gdX i).adm n l → (I.gsX f c i).p.Safe (1 / 2 ^ (128 + I.su i 2)) (fun T w => w.1 = fl ((I.gdX i).stm n l) → t.FitX n l ((I.gsX f c i).lv T w)) [] := by
  simp only [okX, partsX, tasks_iff, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at o
  obtain ⟨⟨o1, -⟩, ⟨o2, o3⟩, o4, o5⟩ := o
  refine ⟨o1, o3, TL.ok_of o4, fun i l => ?_⟩
  have := o5 i l; simp only [fmtX, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨a, d⟩, e, g⟩ := this
  have := sealX_law (a := (opn m).hd i (2 * (opn m).su i 6) (.inl c0, [])) ⟨fun w => ⟨(coreJ_of rfl rfl a).sx _ w, rfl⟩, d⟩ ⟨e, g, _, _, _, o2⟩
  rwa [show ((opn m).cX c i ((opn m).vX i)).2.2.2.map (·.1) = ((opn m).lX i ((opn m).vX i)).2.2.1 by simp [cX, Function.comp_def]] at this
variable (τ ρ) (adv : ByteArray → (ℕ → AdF) × Crt)
/-- the images that pass with the advice adv -/
@[reducible] noncomputable def famX : Fam where
  ι := {m : ByteArray // ∃ (aL : ℕ → AdL τ ρ) (pin : _), (opn m).okX (adv m).1 (adv m).2 aL pin = true}
  m := (·.1)
  inj := Subtype.val_injective
  sz i := have ⟨_, _, o⟩ := i.2; (okX_all o).1.2.trans (by norm_num)
  t i := (opn i.1).tSeal (adv i.1).1
  s i j := (opn i.1).gsX (adv i.1).1 (adv i.1).2 j
  ok i := have ⟨_, _, o⟩ := i.2; have o := (okX_all o).2.2; ⟨o.1, fun j => (o.2 j j.2).1.1⟩
  one _ _ _ := rfl
/-- open m by calls, then the check under the digest so found -/
def chkX (m : ByteArray) (ptr : Tm → ℕ) (pa : Array Q → ℕ) (e : Ob) : P := let I := opn m; let p := I.preX ptr pa; fdP m fun d => I.chkSeal (fun i => let q := p i; ({ q.1 with fd := d }, q.2)) e
/-- a seal that passes on D: the extractor reads lane tables g from D, one a listed word, that meet the leaves' rows on true Keccak-f; V's hold a listed anchor -/
def Down1 (D : TShort.LgShort) (i : (famX τ ρ adv).ι) : Prop := ∀ ptr pa e, (chkX i.1 ptr pa e).Runs (GSeal.prim (· ∈ D)) true → ∃ (x : ((famX τ ρ adv).t i).St) (g W : _),
  (x.i.1, x.nt, x.L, x.ep) = (e.1, e.2.1, e.2.2.1, GSeal.ImagePinning.d32 e.2.2.2 0) ∧ (famX τ ρ adv).Dec D ⟨i, x⟩ g W ∧ ((famX τ ρ adv).t i).FitX x.n x.L g
/-- all images; those whose seals have margin x or more -/
def DownX (D : TShort.LgShort) : Prop := ∀ i, Down1 τ ρ adv D i
def DownG (x : ℕ) (D : TShort.LgShort) : Prop := ∀ i, x ≤ (opn i.1).mX → Down1 τ ρ adv D i
variable {τ ρ adv} (i : (famX τ ρ adv).ι)
abbrev hkX : ((famX τ ρ adv).t i).Ok := ((famX τ ρ adv).ok i).1
/-- a witness of lane j for y, decoded from D; in lane V its K words of block 0 are A -/
def Wit (D : ((famX τ ρ adv).t i).LgK) (j : ℕ) (y A : Dg) : Prop := ∃ w, DecK (hkX i) D j w ∧ (opn i.1).CelX j y w ∧ (j = 0 → d4 w 176 = A)
def DownY (D : ((famX τ ρ adv).t i).LgK) : Prop := ∀ j < 2, ∀ y ln, (((famX τ ρ adv).t i).lf j).Row (FamilyFormats.prim _ (· ∈ D)) y ln → Wit i D j y (anc ln)
omit i
attribute [local irreducible] checkRef GSeal.ImagePinning.gd gdX GSeal.ImagePinning.d32 cps tX vX in
theorem chk_x {I : Im} {ptr pa d B e c} (h : (I.chkSeal (fun i => let q := I.preX ptr pa i; ({ q.1 with fd := d }, q.2)) e).Runs B true) : let t := I.tSeal f
    ∃ x : t.St, (x.i.1, x.nt, x.L, x.ep) = (e.1, e.2.1, e.2.2.1, GSeal.ImagePinning.d32 e.2.2.2 0) ∧ (t.gd x.i).adm x.n x.L ∧ ∃ ρ, ∀ {γ : Type} (p : IOP _ _ _ γ) y, (cx0 1024 (t.gd x.i).tv ρ (t.Nq.stm x)).Run p ((t.gd x.i).ref ()) y → GSeal.Top B (t.Nq.at c d) x p y := by
  obtain ⟨u, h⟩ := gd_ok h
  let x : (I.tSeal f).St := ⟨⟨e.1, u.1⟩, GSeal.ImagePinning.d32 e.2.2.2 0, _, _, _, u.2.1⟩
  exact ⟨x, rfl, u.2.2.1, checkRef_ok (N := (I.tSeal f).Nq.at c d) (x := x) (fun _ r => test_ok (lift_ok _) r) h⟩
attribute [local irreducible] lfX in
theorem lfX_eq {I : Im} : ∀ j < 2, (I.tSeal f).lf j = (I.lfX f j).norm | 0, _ | 1, _ => rfl
theorem leafSeal_row {I : Im} {B b} (l : b.1 < 2) (r : (leafSeal I.kx b).Runs (KeccakPrograms.ByteWires.onL B) true) : ∃ ln, ((I.tSeal f).lf b.1).Row B (itemB b.2) ln ∧ (b.1 = 0 → anc ln = ancB b.2) := by
  have e : ((I.tSeal f).lf b.1).KP = (I.kx b.1).P := by rw [lfX_eq _ l]; rfl
  unfold leafSeal at r; dsimp only at r; split at r; swap; exact (row_of e r).imp fun _ x => ⟨x, fun z => absurd z ‹_›⟩
  obtain ⟨ln, ⟨val, s⟩, g⟩ := row_of (l := { (I.tSeal f).lf b.1 with KP := _ }) rfl r
  refine ⟨ln, ⟨⟨val, e ▸ ⟨s.1, s.2.1, fun x m => s.2.2 x (.tail _ (.tail _ m))⟩⟩, e ▸ g⟩, fun _ => pq_inj (Prod.ext ?_ ?_)⟩
  exacts [by simpa [KeccakPrograms.xs, anc, pq] using s.2.2 _ (.head _), by simpa [KeccakPrograms.xs, anc, pq] using s.2.2 _ (.tail _ (.head _))]
attribute [local irreducible] nlOf KeccakPrograms.ByteWires.cid sec kx in
theorem celX {I : Im} {j} (l : j < 2) : let t := (I.tSeal f).lf j; t.Cell = I.CelX j ∧ t.o = 168 := by rw [lfX_eq _ l, CelX, min_eq_left (by omega)]; exact ⟨cell_eq rfl rfl rfl rfl rfl, rfl⟩
theorem xq4 {I : Im} : ((I.tSeal f).lf 0).nl.xq = 4 := by rw [lfX_eq _ two_pos]; rfl
attribute [local irreducible] opn tSeal CelX in
theorem downY {i : (famX τ ρ adv).ι} {D} (k : ∀ j u, Lf.KnowBlock ((hkX i).2 j u).1 D) (n : ((famX τ ρ adv).t i).nL = 2) : DownY i D := fun j l y ln r => by
  obtain ⟨w, a, b, x⟩ := k j (n ▸ l) y ln r
  refine ⟨w, ⟨n ▸ l, .inl a⟩, (celX l).1 ▸ b, fun e => ?_⟩
  subst e; rw [(celX l).2, xq4] at x
  rw [d4, x 0 (by omega) (by omega), x 1 (by omega) (by omega), x 2 (by omega) (by omega), x 3 (by omega) (by omega)]; rfl
theorem chksSeal_run {I : Im} {G p} : ∀ l, (I.chksSeal p l).Runs G true → ∀ e ∈ l, (I.chkSeal p e).Runs G true
  | [], _ => nofun
  | e :: l, r => by obtain ⟨_, a, b⟩ := OP.runs_bind.1 r; obtain ⟨rfl, b⟩ := gd_ok b; exact List.forall_mem_cons.2 ⟨a, chksSeal_run l b⟩
/-- the partition rule: a block that passes is a list of seals that pass, and their claims cover the block -/
theorem part {I : Im} {k p C A b} (r : (I.blockP p C A b).run gB = true) : (I.blockX k p [] (I.runs C A b)).run gB = true ∧ ∀ v s, (∀ e ∈ I.runs C A b, claimX v s e) → claimP v s C A := by
  obtain ⟨⟨l, -⟩, u⟩ := gd_ok (r ▸ run_runs gB _)
  refine ⟨run_of u, fun v s c J y m => ?_⟩
  have j := (List.getElem?_eq_some_iff.1 m).1; have z : 0 < I.big := Nat.pos_of_mul_pos_right (by omega : 0 < I.big * b.length)
  have w : J / I.big < b.length := Nat.div_lt_of_lt_mul (by omega)
  have q : ((C.drop (I.big * (J / I.big))).take I.big)[J % I.big]? = some y := by rw [List.getElem?_take_of_lt (Nat.mod_lt _ z), List.getElem?_drop, Nat.div_add_mod, m]
  have n := (List.getElem?_eq_some_iff.1 q).1
  have := c _ (List.mem_map_of_mem (a := (b[J / I.big], J / I.big)) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem w))) (J % I.big) (by simpa only [List.length_append, Nat.add_sub_cancel] using n) y ((List.getElem?_append_left n).trans q)
  simp only [List.length_append, Nat.add_sub_cancel, show J % I.big % 2 = J % 2 from Nat.mod_mul_right_mod ..] at this
  split_ifs at this ⊢; exacts [this.imp fun _ x => ⟨by simpa only [List.drop_left] using tabU_sub x.1, x.2⟩, this]
theorem tSeal_k {I : Im} : (I.tSeal f).nL = 2 ∧ ∀ i, ((I.tSeal f).gd i).k = 2 := ⟨rfl, fun _ => rfl⟩
attribute [local irreducible] Im.chkSeal vX lX cps in
theorem chkX_eq {m ptr pa e} (s : m.size < 2 ^ 37) : (chkX m ptr pa e).run gB = ((opn m).chkSeal ((opn m).preX ptr pa) e).run gB := by unfold chkX; dsimp only; rw [fdP_eq s]; rfl
attribute [local irreducible] opn gsX tX gdX okX Im.chkSeal preX in
theorem downG (z D) (k : (famX τ ρ adv).KnowX (fun x g => z ≤ (opn x.1.1).mX → ((famX τ ρ adv).t x.1).FitX x.2.n x.2.L g) D) : DownG τ ρ adv z D := fun i u _ _ _ r =>
  have ⟨x, a, tr, o, b, c⟩ := k i _ _ (fun _ => chk_x (c := (famX τ ρ adv).M.cv i)) r; ⟨x, _, _, a, ⟨tr, o, b, rfl, rfl⟩, c u⟩
theorem mX_le {I : Im} {z} : z ≤ I.mX ↔ z ≤ 12 ∧ ∀ i < I.nf, z ≤ I.su i 2 := by
  simp only [mX, ← List.mem_range]; induction List.range I.nf <;> simp [*, and_left_comm]
attribute [local irreducible] KeccakPrograms.ByteWires.cid sec hw kx in
theorem mK_seal {I : Im} : ∀ j < 2, mK I ≤ 4 + ((I.tSeal f).lf j).nl.mx := fun j l => by
  rw [lfX_eq _ l]; show _ ≤ mL I j; interval_cases j; exacts [min_le_left .., min_le_right ..]
attribute [local irreducible] opn gsX tX gdX okX mX su in
/-- step G at the margin of the seals -/
theorem FinGSeal (z) : (∀ Q, GSeal.ideal.Rare (¬ DownG τ ρ adv z ·) ∅ Q (Q * (1 / 2 ^ (128 + z)) + Q ^ 2 / 2 ^ 257)) ∧
    ∀ T, QGB T (¬ DownG τ ρ adv z ·) (1 / 2 ^ (128 + z)) := by
  have G := Fam.stepX (F := famX τ ρ adv) (z := 128 + z) (Ψ := fun x g => z ≤ (opn x.1.1).mX → ((famX τ ρ adv).t x.1).FitX x.2.n x.2.L g) fun x a => by
    obtain ⟨_, _, o⟩ := x.1.2
    by_cases c : z ≤ (opn x.1.1).mX
    · exact IOP.Safe.mono (epsX (Nat.add_le_add_left ((mX_le.1 c).2 _ x.2.i.2) _)) (fun _ _ _ y e _ => y e) (((okX_all o).2.2.2 _ x.2.i.2).2 _ _ a)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y _ a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
  exact ⟨fun Q => Ideal.rare _ (fun D => mt (downG z D)) fun A a => Ideal.PrC_empty .. ▸ G.1 _ _ A a, fun T => (G.2 T).imp fun _ => mt (downG z _)⟩
attribute [local irreducible] opn okX in
theorem mX4 (i : (famX τ ρ adv).ι) : 4 ≤ (opn i.1).mX := have ⟨_, _, o⟩ := i.2; mX_le.2 ⟨by omega, fun j l => ((okX_all o).2.2.2 j l).1.2⟩
variable (τ ρ adv)
open Classical in
attribute [local irreducible] opn gsX tX gdX okX CelX Im.chkSeal preX chkX Wit leafSeal kx in
theorem FinSeal : let F := famX τ ρ adv
    (∀ m (aL : ℕ → AdL τ ρ) pin, (opn m).okX (adv m).1 (adv m).2 aL pin = true → fdOf gB m = pin ∧ ∃ i : F.ι, i.1 = m) ∧
    (∀ Q, GSeal.ideal.Rare (¬ DownX τ ρ adv ·) ∅ Q (Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257)) ∧
    (∀ T, QGB T (¬ DownX τ ρ adv ·) (1 / 2 ^ 132)) ∧
    ∀ i : F.ι, let I := opn i.1; let t := F.t i; ((t.lf 0).nl.NI ≤ 13 ∧ (t.lf 1).nl.NI ≤ 13) ∧
      (∀ D0 Q, ∀ ω ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) →
        (FamilyFormats.ideal t.κ2 t.hK).Rare (¬ DownY i ·) D0 Q (BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK I)) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
      ∀ ptr pa lf ev, (I.blockX I.kx (I.preX ptr pa) lf ev).run gB = true →
        (∀ DK, (∀ b ∈ lf, ∀ c ∈ (leafSeal I.kx b).calls KeccakPerm.kL, KeccakPrograms.ByteWires.onL (FamilyFormats.prim _ (· ∈ DK)) c) → DownY i DK → ∀ b ∈ lf, Wit i DK b.1 (itemB b.2) (if b.1 = 0 then ancB b.2 else itemB b.2)) ∧
        ∀ e ∈ ev, ∀ DG, (∀ c ∈ (chkX i.1 ptr pa e).calls gB, GSeal.prim (· ∈ DG) c) → Down1 τ ρ adv DG i → ∃ (x : t.St) (g W : _), (x.i.1, x.nt, x.L) = (e.1, e.2.1, e.2.2.1) ∧ F.Dec DG ⟨i, x⟩ g W ∧
          ∀ DK, (∀ J < 2 * x.n, ∀ c < (t.lf (J % 2)).KP.ncall, RealK (KeccakPrograms.gate (g J) c) → FamilyFormats.prim _ (· ∈ DK) (KeccakPrograms.gate (g J) c)) → DownY i DK → claimX (Wit i DK 0) (fun y => Wit i DK 1 y y) e := by
  have G := @FinGSeal τ ρ adv 4
  have d : ∀ D, DownG τ ρ adv 4 D → DownX τ ρ adv D := fun _ k i => k i (mX4 i)
  have w1 : ∀ {i : (famX τ ρ adv).ι} {D j y A B}, j ≠ 0 → Wit i D j y A → Wit i D j y B := fun n => by unfold Wit; exact .imp fun _ x => ⟨x.1, x.2.1, fun e => absurd e n⟩
  refine ⟨fun m aL pin o => ⟨(okX_all o).1.1, ⟨m, aL, pin, o⟩, rfl⟩, fun Q => (G.1 Q).imp fun D => mt (d D),
    fun T => (G.2 T).imp fun _ => mt (d _), fun i => ?_⟩
  obtain ⟨_, _, o⟩ := i.2
  refine ⟨(okX_all o).2.1.2.1, fun _ _ _ a b => Ideal.cap BlakeCipher.rho1 (by positivity) fun c => (stepKX (hkX i) tSeal_k.1 (okX_all o).2.1.2.2 mK_seal a b c).imp fun _ => mt (downY · tSeal_k.1), fun ptr pa lf ev r => ?_⟩
  obtain ⟨x, r⟩ := gd_ok (r ▸ run_runs gB _)
  refine ⟨fun DK c k b m => ?_, fun e m DG c k => ?_⟩
  · have y := Bool.and_eq_true_iff.1 (List.all_eq_true.1 x b m)
    obtain ⟨ln, u, v⟩ := leafSeal_row (of_decide_eq_true y.1) (y.2 ▸ OP.runs_of_calls _ _ (c b m))
    have := k _ (of_decide_eq_true y.1) _ _ u; split; exacts [v ‹_› ▸ this, w1 ‹_› this]
  obtain ⟨x, g, W, a, b, z⟩ := k ptr pa e (by have z := OP.runs_of_calls _ _ c; rwa [show (chkX i.1 ptr pa e).run gB = true from (chkX_eq (okX_all o).1.2).trans (run_of (chksSeal_run _ r e m))] at z)
  obtain ⟨_, _, _, _⟩ := e; simp only [Prod.mk.injEq] at a; obtain ⟨rfl, rfl, rfl, -⟩ := a
  refine ⟨x, g, W, rfl, b, fun DK u k J l y m => ?_⟩
  have n : x.L.length - x.nt = 2 * x.n := by have := x.len.1; rw [tSeal_k.2] at this; omega
  dsimp only at l m ⊢; rw [n] at l ⊢
  obtain ⟨p, q⟩ := z J l y m; have := k _ (Nat.mod_lt J two_pos) y _ ⟨p.1, fun c v => u J l c v (p.2 c v)⟩
  split; exacts [⟨_, q ‹_›, ‹J % 2 = 0› ▸ this⟩, w1 one_ne_zero ((show J % 2 = 1 by omega) ▸ this)]
variable {τ ρ adv}
attribute [local irreducible] nlOf KeccakPrograms.ByteWires.cid shpX sec cidP kx in
theorem cid_seal {I : Im} {j} (l : j < 2) : let y := (I.tSeal f).lf j; let s := (I.cdSeal j).run KeccakPerm.kL; y.cid = ⟨s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0⟩ ∧ y.pm = id := by rw [cdSeal, cidP_run, lfX_eq _ l]; exact ⟨rfl, rfl⟩
attribute [local irreducible] opn tSeal CelX cdSeal ky asc OP.calls KeccakPerm.kL okX in
/-- the premise on D0 is met by a log in which both cids are computed; CelX holds every glue row of the file -/
theorem setUp_ok (i : (famX τ ρ adv).ι) : let I := opn i.1; let t := (famX τ ρ adv).t i
    (∃ D0, (∃ ω, ω ∈ (FamilyFormats.ideal t.κ2 t.hK).con D0) ∧ D0.card ≤ 2 ^ 32 ∧ (∀ e ∈ D0, ¬ FamilyFormats.Wf t.κ2 e.1) ∧ ∀ j < 2, ∃ s, (I.cdSeal j).Runs (KeccakPrograms.ByteWires.onL (FamilyFormats.prim t.κ2 (· ∈ D0))) s ∧ (t.lf j).cid = ⟨s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0⟩) ∧
    ∀ j < 2, ∀ y w, I.CelX j y w → ∀ n, (CellTableRel.glue n ((t.lf j).nl.G id)).Sat w := by
  intro I t
  obtain ⟨_, _, o⟩ := i.2; have h : I.setSeal := (okX_all o).2.1.1; have n3 := ((FinSeal τ ρ adv).2.2.2 i).1
  simp only [setSeal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, OP.callT_eq, List.append_nil] at h
  obtain ⟨⟨⟨c, d⟩, e⟩, n2⟩ := h
  obtain ⟨D, x1, x2, x3, x⟩ := setK (π := t.κ2) (hJ := t.hK) ((((I.cdSeal 0).calls KeccakPerm.kL).reverse ++ ((I.cdSeal 1).calls KeccakPerm.kL).reverse).map fun c => (fun i => c.1.getD i 0, fun i => c.2.getD i 0))
    (List.forall_mem_map.mpr fun y m => by rw [FamilyFormats.kind, FamilyFormats.TL, show t.κ2.kf = false from rfl]; exact c y m) (by rw [List.map_map, List.map_map]; exact ⟨asc_nd ky d, asc_nd ky e⟩)
  refine ⟨⟨D, x1, x2.trans (by rwa [List.length_map]), x3, fun j l => ⟨_, OP.runs_of_calls KeccakPerm.kL _ fun c m => x _ (List.mem_map_of_mem (by interval_cases j <;> simp [m])), (cid_seal l).1⟩⟩, fun j l y w u => ?_⟩
  obtain ⟨⟨g1, -, g3⟩, -⟩ := ((hkX i).2 j (tSeal_k.1 ▸ l)).1.glue
  have v : (t.lf j).nl.NI ≤ 13 ∧ (t.lf j).pm = id := ⟨by interval_cases j; exacts [n3.1, n3.2], (cid_seal l).2⟩
  rw [← (celX (f := (adv i.1).1) l).1] at u
  have u2 : (CellTableRel.glue Lf.gn ((t.lf j).nl.G (t.lf j).pm)).Sat w := u.1.2.2
  rw [v.2] at u2
  refine Lf.glue_ext (fun k s J z => List.flatMap_eq_nil_iff.2 fun q a => if_neg fun c => ?_) u2
  have p := (g3 q a).2.2.2.1.trans_le (Nat.pow_le_pow_right two_pos v.1); have c := c.2.2
  split at c; swap; exact absurd (c ▸ z) (not_le.mpr p)
  change 2 ^ 13 ≤ _ at z; rw [← Nat.add_sub_cancel' (g1.trans v.1), pow_add] at p z
  exact (c ▸ Nat.div_lt_of_lt_mul p).not_ge ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by rwa [Nat.mul_comm]))
#print axioms FinSeal
#print axioms FinGSeal
#print axioms part
#print axioms setUp_ok
end TowerProofs.ByteImages.FTwoLanes
