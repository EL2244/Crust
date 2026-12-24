import TowerChecks.CoinFreeTower
/-! The checks are the verifiers below. The data of each tree are read from the byte string m. Chosen by advice: certificates (equal to the format's numbers but for radii), a renaming of views, places of roots, depths, bodies. -/
set_option maxRecDepth 20000
set_option linter.deprecated false
set_option cleanup.letToHave false
open Classical
namespace Kit
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SlotProgramsModel TowerProofs.SliceQuantum TowerProofs.ReferenceVerifier Leaf TowerProofs.SliceQuantum.Bt TowerProofs.SliceQuantum.Nt TowerProofs.SliceQuantum.TL TowerProofs.ByteImages.FTwoLanes.Im
open TowerProofs.SlotProgramsModel.Rgs (dK0)
/-- the batch's format record, slot program and schedule -/
def vkB (m : ByteArray) : Vk := { (opn m).v with f := nF { fmtK (sec m 3) with ns := (opn m).nb } }
/-- the leaf's shape and circuit -/
def nlL (m : ByteArray) (j : ℕ) : ReferenceVerifier.NL := { nlOf (shpLane m j) (sec m (7 + 11 * j)) with CB := cbQ }
/-- the text of a leaf format on the item y and the tape p -/
def txL (F : Lf) (y : Dg) (p : List K) := KeccakPrograms.nat ⟨F.KP.VT, fun _ _ => 0, fun i => q2 (y.l.getD (i - 1) 0) 0⟩ (KeccakPrograms.start false 20 (F.cid.l.map KeccakPrograms.e) F.kv) p
theorem text_ex {l : Lf} (h : l.Ok) {B y p z} (r : (txL l y p).Runs B (some z)) : ∃ b, FamilyFormats.Ex B l.N () l.tree (some l.cid) [] [] (y.l.map KeccakPrograms.e, b) := by
  obtain ⟨_, _, _, t, -⟩ := h.txt; obtain ⟨_, _, _, a⟩ := h.agr; replace t := KeccakPrograms.checkLanes_ok t
  simp only [KeccakPrograms.check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at t
  have h1 : ∀ b, vw l.KP.VT 1 (KeccakPrograms.e b) = q2 0 b := fun b => by
    have := KeccakPrograms.lv1 (P := l.KP) (ln := fun _ => b) (pub := fun _ => 0) (val := fun _ => 0) (fun x => (Q.apl_congr x _ t.1).trans (Q.apl_id x)) [0]
    simpa [KeccakPrograms.lv, SlotProgramsModel.ev, atom, KeccakPrograms.place, KeccakPrograms.xs, KeccakPrograms.e] using this
  rw [txL, KeccakPrograms.start, show List.map cst _ = _ from List.map_id _] at r
  obtain ⟨b, -, x⟩ := KeccakPrograms.body_ex (N := l.N) (f := ()) h1 (fun _ => ⟨rfl, rfl, rfl⟩) h.lay.1 l.kv _ _ [] _ 0 false [] [] _ default h.lay.2 nofun nofun (fun _ => rfl) nofun r
  have := x default nofun
  rw [List.length_nil, if_pos h.lay.1] at this; exact agreeK_sound a this
attribute [local irreducible] GSeal.ImagePinning.fdOf GSeal.ImagePinning.places
variable {m : ByteArray} {σ τ ρ : Type} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin}
attribute [local irreducible] ReferenceVerifier.agree Bt.tg Bt.shp Vk.ref Im.lf FOneLane.Im.fdBatch Im.em Im.h hdLanes Lf.parts in
theorem tg_ok {I : Im} (o : I.ok a f aL row pin = true) (b : (I.t0 a f).bat 0 = true) : (I.t0 a f).tg 0 ((I.t0 a f).vk 0).ref = true := by
  have k : (!(I.t0 a f).bat 0 || (I.t0 a f).t2 ⟨a.vid, 1, a.ptr, fun _ => a.V 0⟩ 0) = true := tasks_iff.1 (Bool.and_eq_true_iff.1 o).2 _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨0, List.mem_finRange _, .head _⟩))))
  rw [b] at k; exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).2).2
variable (o : okBase (opn m) a f aL row pin = true)
include o
attribute [local irreducible] nlOf KeccakPrograms.ByteWires.cid shpLane sec KeccakPrograms.ByteWires.parse KeccakPrograms.long KeccakPrograms.ByteWires.check Cel okDisj Im.ok KeccakPrograms.check KeccakPrograms.okK in
/-- LEAF: one format; a long form that passes runs the format's text, and the calls of the text hold a run of a safe tree -/
theorem leaf_verifier {j} (l : j < 2) : ∃ (F : Lf) (h : F.Ok), (let s := KeccakPrograms.ByteWires.cid (shpLane m j) (sec m (6 + 11 * j)) (sec m (7 + 11 * j)); F.cid = ⟨s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0⟩ ∧ F.nl = nlL m j ∧ F.pm = id ∧ F.inst = id ∧ F.KP = (prog m j).P) ∧
    KeccakPrograms.okK F.KP.VT false 20 F.ncap F.hh F.nb 63 F.hd F.kv 0 0 0 false = true ∧ F.tree.Safe (1 / 2 ^ 132) (fun T z => ∀ y : Dg, z.1 = y.l.map KeccakPrograms.e → Cel (opn m) j y (Lf.ex h T z)) [] ∧
    (∀ B y ln, (long m j y ln).Runs B true → ∃ p z, (txL F y p).Runs B (some z)) ∧ ∀ B y p z, (txL F y p).Runs B (some z) → ∃ b, FamilyFormats.Ex B F.N () F.tree (some F.cid) [] [] (y.l.map KeccakPrograms.e, b) := by
  have o8 := (Bool.and_eq_true_iff.1 o).2; have h := ((FTwoLanes.Im.ok_all (okDisj_ok o8).1).2.2.1.2 j l).1; have r := fun B y ln => row_long o8 l B y ln
  have c := cel (opn m) (a := a) (f := f) j; have k := (kp_eq (opn m) (a := a) (f := pinF (opn m) f) j l).2
  have e : (fun F : Lf => let s := KeccakPrograms.ByteWires.cid (shpLane m j) (sec m (6 + 11 * j)) (sec m (7 + 11 * j)); F.cid = ⟨s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0⟩ ∧ F.nl = nlL m j ∧ F.pm = id ∧ F.inst = id) (((opn m).tLanes a (pinF (opn m) f)).lf j) := by
    rw [lf_eq, min_eq_left (by omega)]; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [kp_prog] at r k; generalize ((opn m).tLanes a (pinF (opn m) f)).lf j = y at h r c k e
  obtain ⟨_, _, _, t⟩ := h.txt
  rw [← c]; exact ⟨y, h, ⟨e.1, e.2.1, e.2.2.1, e.2.2.2, k⟩, h.lay.2, Lf.safe h, fun B z ln u => have ⟨⟨_, s⟩, c⟩ := (r _ _ _).2 u; have ⟨_, x⟩ := KeccakPrograms.check_sound (KeccakPrograms.checkLanes_ok t.1) s B c; ⟨_, _, x⟩, fun _ _ _ _ u => text_ex h u⟩
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em Im.h KeccakPrograms.ByteWires.parse sec pg okDisj hw mixN Vk.VK Rgs.clK opOk okBack sym heads checkL okN nodeCheck okH Tag.tagK ReferenceVerifier.Bot Vk.ref in
/-- BATCH: one body; the check runs its text t; the calls of t, or those of the check on the slice Nar, hold a run of a safe tree -/
theorem batch_verifier (u : (opn m).ns < (opn m).nf) : ∃ (ro dp c s VT body : _), let N := layB (opn m).fdBatch ro dp; let k := vkB m; let q := k.f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩; let p := k.VK (coin0 1024) dK0 q k.f.lv.tail c s
    let t := fun L x π => SlotProgramsModel.nat ⟨VT, fun _ _ => 0, x⟩ (last ⟨1, (opn m).nb, [(opn m).fdBatch], body⟩ (opn m).fdBatch (wds L)) π
    (ReferenceVerifier.Bot k.f q k.f.lv.tail s c ∧ okH ro (ModelParams.tb1 1 dp) ModelParams.kk 1024 1 body 0 0 [] 0 false = true ∧ (after body).isEmpty = true ∧
      Tag.tagK VT [(opn m).fdBatch] (opn m).nb body (k.ref.filterMap fun | .coin g _ _ => some g | _ => none) (k.ref.flatMap fun | .lag n => List.range' (if n = 3 then 1 else 2) n | _ => []) = true) ∧
    p.Safe (1 / 2 ^ 132) (fun T z => RelB m (dK0 z.1) fun J => (Rgs.clK 1024 k q k.f.lv.tail c s (fun _ => ()) T z J).ln) [] ∧
    (∀ B L q, ((opn m).cli L q).Runs B true → 2 * L.length = (opn m).nb ∧ ∃ x π z, (t L x π).Runs (fun g => if g.1.ct.d = LF then B g else RealB g) (some z)) ∧
    ∀ B : Rows.In × Rows.Out → Prop, (∀ z y y', B (z, y) → B (z, y') → y = y') → ∀ L, (∃ q, ((opn m).cli L q).Runs (mixN B) true) ∨ (2 * L.length = (opn m).nb ∧ ∃ x π z, (t L x π).Runs B (some z)) →
      ∃ z, BlakeCipher.Ex B N 0 p (N.fd 0) [] 0 [] [] z ∧ (List.range (opn m).nb).map (dK0 z.1) = wds L := by
  have o8 := (Bool.and_eq_true_iff.1 o).2; obtain ⟨-, ⟨h, n, b, e⟩, -⟩ := parts3 o8 u; have ok := (FTwoLanes.Im.ok_all (okDisj_ok o8).1).2.2.1
  rw [show vkB m = ((opn m).tLanes a (pinF (opn m) f)).vk 0 from rfl]
  refine ⟨a.ro 0, fun l => (a.tbl 0 l).elim id id, _, _, a.VT, a.body 0, ⟨h.good.lv.2.2, h.lay.2, h.lay.1, tg_ok (okDisj_ok o8).1 b⟩, IOP.Safe.mono (eps h.un.1) (fun T z _ y J l => ?_) (clU_ok h.good), fun B L q r => ?_, fun B c L r => ?_⟩
  · change min (hw m 11) 15 = _ at e
    have := y J (by rw [e, pow_succ] at l; omega); rw [n] at this
    exact ⟨⟨_, this.1⟩, fun c l => this.2 c (l.trans_le h.un.2.1)⟩
  · obtain ⟨u, r⟩ := GSeal.ImagePinning.gd_ok r; have k := (okDisj_ok o8).2 _ (.head _)
    replace k := (Bool.or_eq_true_iff.1 k).resolve_left (by simpa using u.1)
    exact ⟨u.2, node_run (fun f hf X => by have := child_sim hf ⟨1, (opn m).nb, [(opn m).fdBatch], a.body 0⟩ (cst (opn m).fdBatch.1, cst (opn m).fdBatch.2) [] X (k := fun _ => .ret []) (k' := fun _ => .ret []) fun _ => .ret []; rwa [hf, hf] at this)
      (((wds_len L).trans u.2).symm ▸ k) ((sl_iff _).1 r)⟩
  · obtain ⟨q, r⟩ | ⟨w, x, π, z, r⟩ := r
    · have := TL.pass_ex ok c (cli_nar o8 r); rw [Bt.p, if_pos b] at this; exact this
    obtain ⟨_, _, g, -⟩ := child_inv (TL.regd ok b) (.inl ⟨rfl, rfl⟩) ((wds_len L).trans w) r
    have := TL.pass_ex ok c ⟨b, _, _, fun _ _ _ _ => rfl, g⟩; rw [Bt.p, if_pos b] at this; exact this
attribute [local irreducible] Im.lf FOneLane.Im.fdBatch Im.em Im.h KeccakPrograms.ByteWires.parse sec pg okDisj hw Im.chk Im.pre Im.sf GSeal.ImagePinning.fmtT TopL.VS TopL.cl Im.fp in
/-- TOP: statements x carry format i, lengths n, nt, list L and context ep -/
theorem top_verifier : ∃ (N : GSeal.FStmt) (i n nt : N.X → ℕ) (L : N.X → List Dg) (ep : N.X → Rows.D) (VT μ : _) (c : ℕ → _) (TB : ℕ → TowerProofs.T2 Q) (tv : _),
    let P := ByteImages.ren VT μ (pg (sec m 2)).P; let v := fun i => (opn m).tl P (c i) i; let p := fun x => (v (i x)).VS (TB (i x))
    let ad := fun x => let u := v (i x); ((opn m).top (i x) ∧ (opn m).fp (i x)) ∧ n x ≤ 2 ^ (u.f.gg + u.lb) ∧ n x % 2 = 0 ∧ n x < (L x).length ∧ (L x).length ≤ n x + 2 ^ u.la ∧ ⟨0, 0, 0, 0⟩ ∉ (L x).take (n x)
    (renOk VT μ (pg (sec m 2)).P = true ∧ ∀ i, Tabs (v i).f P (TB i) tv) ∧
    (∀ x, (∀ d, N.sid x d = ⟨pin, ⟨0, (ep x).d, 0, 0⟩, d, ⟨.ofNat 64 (n x + 2 ^ 32 * (i x % 256 + 256 * nt x)), (ep x).a, (ep x).b, (ep x).c⟩⟩) ∧
      (let k := ((L x).length + 2) / 3; N.lh x = lg k ∧ N.lst x = flat (L x) ++ List.replicate (12 * k - 4 * (L x).length) 0) ∧ (ad x →
      let u := v (i x); let M := 2 ^ (u.f.gg + u.lb); (N.stm x = fl (wds ((List.range (M + 2 ^ u.la)).map (slL M (n x) (L x).toArray))) ∧ N.skip x = 4 ∧ N.dp x = dpO u.f ∧ N.nw x = fun l => if l = 0 then 76 else nwO u.f l) ∧
      (u.p.ok = true ∧ (u.p.mn = 1 ∧ u.p.md = u.p.n) ∧ u.p.R = 8 ∧ ReferenceVerifier.Num u.f (u.q 0) u.p.X 8 (u.f.LN + 9) u.p.n u.p.k u.p.t u.p.gq u.p.gf ∧ u.p.nv = u.f.LN + 9 ∧ ReferenceVerifier.Up u.f u.p.k u.p.nv (u.q 1 :: u.f.lv.drop 2) (u.v :: u.s)) ∧
      (p x).Safe (1 / 2 ^ 132) (fun T z => z.1 = N.stm x → RelT m u.f.gg (n x) (L x) (u.cl T z)) [])) ∧
    ∀ B ptr pa e, (opn m).top e.1 ∧ (opn m).fp e.1 → ((opn m).chk ((opn m).pre ptr pa) e).Runs B true →
      ∃ x z, ad x ∧ (i x, nt x, L x) = (e.1, e.2.1, e.2.2.1) ∧ ep x = GSeal.ImagePinning.d32 e.2.2.2 0 ∧ n x + nt x = (L x).length ∧ GSeal.Top B N x (p x) (N.stm x, z) := by
  have o7 := (okDisj_ok (Bool.and_eq_true_iff.1 o).2).1; obtain ⟨fd, rn, -, lw⟩ := FTwoLanes.Im.ok_all o7
  let t := (opn m).tLanes a (pinF (opn m) f); let v := fun i : ℕ => (opn m).tl (((opn m).t0 a (pinF (opn m) f)).T 15) (a.lv (1 + i)) i
  have gd : ∀ x : t.St, (opn m).top x.i → t.gd x.i = _ := fun x c => gd_top (i := x.i) c ((opn m).t0 a (pinF (opn m) f)).tv
  refine ⟨t.Nq, (·.i), (·.n), (·.nt), (·.L), (·.ep), a.VT, a.μ 0, fun i => a.lv (1 + i), fun i => t.tb (v i).f, t.tv, ⟨rn, fun i => TL.tabs (t := t.toTL) (f := (v i).f) (show 11 ≤ 15 by omega)⟩,
    fun x => ⟨fun d => by dsimp only [TLanes.Nq]; rw [show (t.gd x.i).fd = pin from (gd_fd ..).trans fd, show (t.gd x.i).id = x.i from gd_id ..], ⟨rfl, rfl⟩, fun ⟨c, a1, _, a3, _, a5⟩ => ?_⟩, fun B ptr pa e c r => ?_⟩
  · have k := top_ok o7 x.i c.1 c.2; dsimp only; rw [gd x c.1]
    have ⟨n0, n5, _, n1, n2, n3, n4⟩ := (k.2.2.1 0).lv
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨n0, n5, n2, by rw [n2, n3] at n1; exact n1, n3, n4⟩, IOP.Safe.mono (eps k.1) (fun T w _ y s => ⟨⟨a1, a3, a5⟩, fun j l => ⟨(y.1 j l).1, (sat_ren rn _).1 (y.1 j l).2⟩, ?_⟩) (TopL.safeS k.2)⟩
    have ps : ∀ I < 2 ^ ((v x.i).f.gg + (v x.i).lb) + 2 ^ (v x.i).la, prS dK0 w.1 I = pq (slL (2 ^ ((v x.i).f.gg + (v x.i).lb)) x.n x.L.toArray I) := fun I q => by rw [s, ← item_wds (f := slL _ x.n x.L.toArray) q, pq_item]; simp only [prS, dK0, toQ_fl']; rfl
    obtain ⟨z, z1, z2⟩ := y.2
    exact ⟨z, fun j l i q => (item_ren rn (fun b q => ps _ (Nat.add_lt_add_left q _)) _ _ _).1 (z1 j l i q), .trans (Multiset.map_congr rfl fun i q => congrArg _ (ps i ((Finset.mem_range.1 q).trans_le (Nat.le_add_right _ _))).symm) z2⟩
  · obtain ⟨x, e1, e2, ad, ρ, k⟩ := FTwoLanes.Im.chk_ok (f := pinF (opn m) f) rn r
    rw [← show x.i.1 = e.1 from congrArg (·.1) e1] at c
    have l := lw x.i; rw [show (opn m).gs a (pinF (opn m) f) x.i = t.liftS (v x.i) 0 (opn m).h (opn m).sf true by unfold Im.gs; dsimp only; rw [if_pos c.1, c.2]; rfl] at l
    obtain ⟨z, q⟩ := l.run ρ (t.Nq.stm x)
    exact ⟨x, z, ⟨c, by rw [gd x c.1] at ad; exact of_decide_eq_true ad⟩, e1, e2, by have := x.len.1; rw [gd x c.1] at this; change _ = 1 * _ + _ at this; dsimp only; omega, k _ _ q⟩
#print axioms leaf_verifier
#print axioms batch_verifier
#print axioms top_verifier
end Kit
