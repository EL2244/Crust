import RecursiveGate.RootCheckExec
import RecursiveGate.Interface
import RecursiveGate.WholeMessageLayer
import Region.EvaluatorTable
import RecursiveGate.NarrowVerifier
import RecursiveGate.HeaderHash
import RecursiveVerifier.NativeCheckRun
/-! The root check: what Check accepts is accepted, with true claims and a true accumulator, on any log that holds its messages; for any oracle h on whole messages, any registry and shape. -/
set_option linter.deprecated false
namespace RecursiveGate.RootCheck
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider LedgerRules.RecursiveRows
open TowerProofs (Log mle)
open TowerProofs.ChildLayoutSteps (Cell)
attribute [local irreducible] Wp
/-- the call on key and message a; its cell under h -/
def wi (a : List K) : Wi := (w4 a 0, ⟨(a.drop 4).take 2048, length_take_le ..⟩)
def xh (h : Orc) (z : Wi) : Cell := fun j => let y := h (uD z.1) (ms z) j; ⟨cD y.1, cD y.2⟩
theorem xh_xof (c) : xh (xof c) = xo c := rfl
/-- every function on whole messages is such an oracle -/
theorem xh_all (H : Wi → Cell) : ∃ h, xh h = H := ⟨fun k m j => let y := H (wi (k.l ++ m)) (.ofNat _ j); (uD y.lo, uD y.hi), funext fun ⟨k, m, l⟩ => funext fun j => by
  have : wi ((uD k).l ++ m) = (k, ⟨m, l⟩) := Prod.ext rfl (Subtype.ext (take_of_length_le l))
  simp only [xh, ms, this, Fin.ofNat_val_eq_self]; rfl⟩
variable (h : Orc) (B : Log Wi Cell) (r : Env)
def Has (a : List K) : Prop := B (wi a, xh h (wi a))
def cells (l : List (List K × List K)) : Sg := l.map fun x => (x.1, xh h (wi x.2))
def At (o : ℕ) (_ : NodeText.Cu) : Prop := Has h B (msg r o)
variable {h B r}
theorem wp_pin (a) : Wp r (At h B r) (pin a) fun y => vk r y = vk r a ∧ Has h B (vk r a) := by
  unfold pin
  wp wp_need _ with -, l
  wp wp_any _ with v, -
  wp wp_eqs (len_R ..) with -, e
  wp wp_log _ _ with -, b
  have l := of_decide_eq_true l
  rw [At, msg, show (a.length + 4096 * v) % 4096 = a.length by omega, show (a.length + 4096 * v) / 4096 = v by omega] at b
  exact .pure ⟨e, by rw [← e, vk, map_R]; exact b⟩
theorem v_sw {b c} (e : b.v r = RowChecker.bitK c) (x y) : (sw b x y).v r = (if c then y else x).v r := by
  rw [sw, v_xr, v_ap]; simp only [sem, map_cons, getD_cons_succ, getD_cons_zero, e, v_xr]; cases c <;> simp [RowChecker.bitK]
theorem wp_pr (u) {b c} (e : b.v r = RowChecker.bitK c) : Wp r (At h B r) (pr u b) fun p => p.length = 8 ∧ w4 (vk r p) (4 * c.toNat) = D4 r u :=
  (wp_any _).bind fun _ _ => .pure ⟨rfl, by simp only [vk, CompiledCircuits.zip, Leaf.D.l, cons_append, nil_append, map_cons, v_sw e]; cases c <;> rfl⟩
variable (hx : r.x 20 = ora h)
include hx
theorem wp_ask (y) {j} (l : j < 257) (n) : Wp r (At h B r) (ask y j n) fun o => let c := xh h (wi (vk r y)) (.ofNat _ j); vk r o = R n ((c.lo.l ++ c.hi.l).getD · 0) :=
  (wp_vars _ _).bind fun _ e => (wp_eqs e).bind fun _ e => .pure (e.trans (by
    simp only [vk, hint, map_R, v_out, sem, hx, ora, map_cons, v_c64, getD_cons_zero, BitVec.toNat_ofNat, xh, Fin.val_ofNat, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]; rfl))
theorem wp_kh (k) {m : List Tm} (l : m.length ≤ 2048) : Wp r (At h B r) (kh k m) fun y => (xh h (wi (vk r y.2)) 0).lo = D4 r y.1 ∧ ∃ z, B (z, xh h (wi (vk r y.2))) ∧ ms z = vk r m ∧ z.1 = D4 r k :=
  (wp_pin _).bind fun _ a => (wp_ask hx _ (by omega) 4).bind fun _ e => .pure ⟨(D4_of (e := []) e).symm, wi (vk r (k.l ++ m)), a.1 ▸ a.2, take_of_length_le (l := vk r m) (by rwa [vk, length_map]), rfl⟩
theorem wp_lf (k) {m : List Tm} (l : m.length ≤ 2048) : Wp r (At h B r) (lf k m) fun y => ∃ e, B e ∧ WholeMessageStep.dg e = D4 r y ∧ ms e.1 = vk r m ∧ e.1.1 = D4 r k := (wp_kh hx k l).bind fun _ ⟨a, _, b⟩ => .pure ⟨_, b.1, a, b.2⟩
/-- the oracle's primitives are sound -/
def natOk (kk) : (nat kk).Ok r (At h B r) B where
  cl y := xh h (wi (vk r y))
  Hv _ := True
  TI _ _ _ w s := vk r s = w
  kh k _ l := (wp_kh hx k (by omega)).mono fun _ a => ⟨trivial, a⟩
  xo _ _ hi l := (wp_ask hx _ (by omega) _).mono fun _ a => a.trans (by cases hi <;> rfl)
  lf k _ l := wp_lf hx k (by omega)
  nd k u _ _ e := (wp_pr u e).bind fun _ a => (wp_lf hx k (by omega)).mono fun _ ⟨z, b⟩ => ⟨z, b.1, b.2.1, b.2.2.1 ▸ a.2⟩
  t0 _ _ := rfl
  tp u _ _ i _ e := (wp_pr u e).bind fun p a => .pure ⟨vk r p, (length_map _).trans a.1, a.2, i ▸ map_append⟩
  te i l e := (wp_lf hx _ (by have := (length_map _).symm.trans ((congrArg length i).trans e); omega)).mono fun _ ⟨z, b⟩ => ⟨z, b.1, b.2.1, b.2.2.1.trans i⟩
omit hx
theorem v1F_n (k u a t w s) : v1F k u a t w s = v1n k u a t w s := by
  have : ∀ q : ℕ, (#[a, a * a, 1, 0, 0, 0] : LedgerRules.BackendDecider.Fs)[q]! = (#[a, a * a, 1] : LedgerRules.BackendDecider.Fs)[q]! := fun q => by rcases q with _ | _ | _ | _ | _ | _ | q <;> rfl
  simp only [v1F, v1n, valK, eqF_eq, this]
theorem v2F_g {b zb nb} (o : cOkF b zb nb = true) {cf t Q : LedgerRules.BackendDecider.Fs} (lt : t.size = nb + 8) (lq : Q.size = nb + 8) :
    φ (v2F b cf t Q) = mle (ls Q) fun y => ∑ q ∈ Finset.range 32, φ cf[q]! * mle ((ls t).drop 6) fun x => mgL (256 * zb) (Gm b q x) y := by
  rw [v2F_n o (by omega) (by omega), mle_s]; have o := hG (cOkF_ok o); have s := ls_len Q
  rw [v2n, valC_eq (n := nb + 8) fun q r e u => o.1 ▸ o.2.2 q r e u]
  refine Finset.sum_congr rfl fun q m => congrArg _ (Eq.trans ?_ (mle_sw _ _ _))
  rw [← sum_eqT (n := t.size - 6) (by simp [ls_len]), o.1]
  refine Finset.sum_congr rfl fun x _ => congrArg₂ _ (by rw [φ_eq, ls_ext, take_of_length_le (by simp [ls_len])]) ?_
  rw [TowerProofs.mle_eq, s, lq]; refine Finset.sum_congr rfl fun y _ => ?_
  simp only [φ_gv, φ_eq, ls_ext]
  rw [take_of_length_le (by simp; omega), mul_comm (TowerProofs.eqT _ _), drop_zero, Nat.sub_zero, ← eqT_cut (k := 8) (i := y % 256) _ (by omega) (by omega), mul_comm, show y % 256 + 2 ^ 8 * (y / 256) = y by omega]
/-- ver_n for any log of messages, with the run named -/
theorem ver_h {r0 B Ms S dm} {P : Hp} (O : P.Ok r0 B Ms) (R : Rg) (h : Fit S) (un : Sx.un (.inl S) = none) (ky xs) : Wp r0 B (verH P (NodeText.sp S dm) (stp (NodeText.sp S dm).sg) ky xs) fun y => ∀ m d, let n := fun G => (⟨m, d, G, vk r0 y.1.v1.l, vk r0 y.1.v2.l⟩ : Nm)
    R.key.l = vk r0 ky.l → vk r0 xs = (n []).x → R.sh (n []).id = .inl S → y.1.Ok r0 R Ms (n (y.2.map fun u => (vk r0 u.1, O.cl u.2.2))) := by
  have id : ∀ {n : Nm}, vk r0 xs = n.x → ((gk xs 5).v r0).toNat = n.id := fun e => by rw [v_gk, e]; rfl
  by_cases q : R.sh ((gk xs 5).v r0).toNat = .inl S; swap
  · exact (wp_any _).mono fun _ _ m d _ e u => (q (id e ▸ u)).elim
  have ly : R.ly ((gk xs 5).v r0).toNat = S.sh 0 := by rw [Rg.ly, q, Sx.ly, un]; rfl
  rw [show stp (NodeText.sp S dm).sg = steps (R.ly _).sg by rw [ly]; simp only [Shp.sh, Tag.segs, Nat.add_sub_cancel_left]; rfl, verH]
  wp (WideChildren.wp_ver (Ω := layerOk O R xs) h (by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> rw [ly]; rfl; swap; rfl; swap; rfl
      show _ + 3 * S.zk.toNat = _ + ite (S.zk = true) _ _; cases S.zk <;> rfl) (fun q r => mbL (kr R.k q r)) ky xs).and
    (wp_trace (Ω := layerOk O R xs) (Hist := fun t G => G = O.hist t ∧ Tw.k0 t = ky ∧ D4 r0 (Tw.st t) = (G.map fun y => (y.2 0).lo).getLastD (D4 r0 ky))
      (fun t m f u G s a => ⟨_, s.2.1, by rw [a.1]; exact s.2.2.2.1.symm, s.2.2.1.trans a.2.1, by rw [map_append]; exact s.2.1.2.symm.trans getLastD_concat.symm⟩)
      ky (fun t i => ⟨(congrArg (map _) i.2.2.2).symm, i.1, congrArg _ i.2.1⟩) h.2.2.2.2.2.1 xs) with y, ⟨⟨f, lw, ⟨i, -⟩, t, e, i0, k⟩, G, ⟨g1, g2, g3⟩, -, g4, p1, p2, p3, p4, p5, p6, p7⟩
  wp wp_need _ with -, ns
  refine .pure fun m d a b c => ?_
  rw [show map _ (Tw.hs y.2.2.2) = G from g1.symm]
  have ky' : D4 r0 ky = R.key := D4_of (y := ky.l) (e := []) (a.symm.trans (append_nil _).symm)
  have st : D4 r0 (Tw.st y.2.2.2) = R.st ⟨m, d, G, vk r0 y.1.v1.l, vk r0 y.2.2.1.l⟩ := g3.trans (congrArg _ ky')
  have r := i.1 (by rw [g2]; exact ky'); rw [← g1, of_decide_eq_true ns, st] at r
  have ac := fun Mg v1 v2 => (Hp.Ok.Kp.acc _ i0 ky' (k Mg v1 v2)).1
  rw [← g1] at ac
  generalize ((gk xs 5).v r0).toNat = j at q r ac id; cases id b
  have hs : fn r0 y.1.s = _ := (fn_of p7).2
  unfold Vo.Ok Rg.Tru Rg.Tr2 Rg.V Rg.cf Rg.fr Rg.kl Rg.s
  simp only [show Nm.id ⟨m, d, G, vk r0 y.1.v1.l, vk r0 y.2.2.1.l⟩ = Nm.id ⟨m, d, [], vk r0 y.1.v1.l, vk r0 y.2.2.1.l⟩ from rfl, q, Sx.VL, un, Option.elim, Sum.elim_inl, Sum.isRight_inl, Bool.false_eq_true, false_and, if_false, one_mul, _root_.id]
  rw [show pt G (.inl S) = ⟨ev r0 y.1.mu, ev r0 y.1.al, [ev r0 y.1.z], vs r0 y.1.xz, vs r0 y.1.rl, vs r0 y.2.1, _⟩ by rw [p1, p2, p3, p4, p5, p6, pt, un]; rfl]
  refine ⟨⟨r, g4.trans b, st ▸ rfl⟩, ⟨⟨rfl, (fn_vs ..).trans (by rw [f.sel]; rfl)⟩, rfl, rfl, rfl, rfl⟩, ⟨p7, (vs_eq _).trans (by rw [f.cf.1]; exact R_cg f.cf.2), fun _ => f.s6⟩, fun ⟨u, _⟩ => ⟨e, ?_⟩⟩
  rw [← show vk r0 xs = Nm.x ⟨m, d, G, _, _⟩ from b]
  exact ac _ (u.1.trans (Finset.sum_congr rfl fun c l => by rw [hs, TowerProofs.trunc, if_pos (Finset.mem_range.1 l)]; rfl)) u.2
variable (h) (R : Rg) (i : ℕ) (y : Vr)
/-- the name of the run: header, digest, segments, claims -/
def nm (r : Env) (m : List K) (d : TowerProofs.Rows.D) : Nm := ⟨m, d, cells h (run y r), vk r y.y.1.1.v1.l, vk r y.y.1.1.v2.l⟩
/-- y is a verifier for the id i -/
def Vr.Ok : Prop := y.n = (R.s i).nb ∧ ∀ h B r, r.x 20 = ora h → Sat r (At h B r) y.y.2 → ∀ m d, let n := nm h y r m d; let p := pt n.G (R.sh i); R.key.l = vk r (FrameRows.v4 2).l → vk r xs = n.x → n.id = i → y.y.1.1.Ok r R B n ∧
  φ (y.v1 r) = ∑ c ∈ Finset.range 64, mle p.rl (fun j => (if (R.sh i).isRight then (wf (R.fr i) ((R.s i).nb - 11)).M p.al p.gp else (R.fr i).M (p.gp.headD 0) p.al p.xz) (j + 256 * c)) * p.s c
variable {h R i y}
theorem narrow_ok {S} (q : R.sh i = .inl S) (t : Fit S) (un : Sx.un (.inl S) = none) (ko : kOk R.k = true) (kk dm) : (narrow R.k (text kk (NodeText.sp S dm)) S.nb).Ok R i := ⟨by rw [Rg.s, q]; rfl, fun h B r hx z m d a b c => by
  have w := ver_h (dm := dm) (natOk (B := B) hx kk) R t un (FrameRows.v4 2) xs
  unfold Wp at w; replace w := w {}
  unfold narrow text nm run cells at *; dsimp only at *
  generalize (verH (nat kk) (NodeText.sp S dm) (stp (NodeText.sp S dm).sg) (FrameRows.v4 2) xs).run {} = y at *
  replace w := w z m d a b (c ▸ q); rw [map_map] at *
  refine ⟨w, ?_⟩
  obtain ⟨-, ⟨⟨e1, -⟩, e2, e3, e4, -⟩, ⟨e5, -⟩, -⟩ := w
  erw [c] at e1 e2 e3 e4 e5
  have l4 := congrArg length e4; have l5 := congrArg length e5
  rw [v1F_n, v1_eq ko S _ _ _ ((fs_len ..).trans ((length_map _).symm.trans (l4.trans (by rw [q, pt, un]; exact len_R ..)))) ((fs_len ..).trans ((length_map _).symm.trans (l5.trans (len_R ..))))]
  simp only [φ_fE, ls_fs, fs_get, Fr.v1]
  erw [← e1, ← e2, ← e3, ← e4]
  simp only [Rg.fr, Rg.kl, Rg.s, q, Sum.elim_inl, Sum.isRight_inl, Bool.false_eq_true, if_false, _root_.id] at e5 ⊢
  rw [show NodeText.ev r (g y.1.1.gp 0) = (vs r y.1.1.gp).headD 0 by cases y.1.1.gp; exact iF_zero; rfl]
  exact Finset.sum_congr rfl fun c l => by rw [(fn_of e5).2, TowerProofs.trunc, if_pos (Finset.mem_range.1 l)]; rfl⟩
/-- closed tests for an id -/
def Fine (R : Rg) (i : ℕ) : Prop := (i ∈ R.ids ∧ i < 256 ∧ 12 ≤ R.nb i ∧ R.rg i = false ∧ (R.nq i → qOf R.C (R.ib i) = some R.rd ∧ RegionReader.wf R.rd = true ∧ RegionReader.n2 R.rd ≤ R.np i)) ∧ kOk R.k = true ∧ cOkF (R.C i) (R.s i).zb (R.s i).nb = true ∧ ∀ j, 0 < j → j < 2 ^ R.ib i → ∃ zb nb, nb ≤ R.nb i ∧ cOkF (R.C j) zb nb = true
theorem Fine.nrg (f : Fine R i) : ¬ R.rg i = true := Bool.eq_false_iff.1 f.1.2.2.2.1
variable (f : Fine R i) (o : y.Ok R i) {rank : ℕ} {d : Leaf.Dg} {t : List K}
include f o
theorem verify_ok {pf} : let m := stm (uD R.key) i rank d; let r := ρ h (R.C i) y m pf; let n := nm h y r (.ofNat 64 i :: .ofNat 64 rank :: t) (cD d)
    verify h (R.C i) y m pf = true → (∀ a ∈ asks y r, Has h B a) → n.id = i ∧ y.y.1.1.Ok r R B n ∧ R.Tru n := by
  intro m r n v b; have id : n.id = i := Nat.mod_eq_of_lt (by have := f.1.2.1; omega)
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at v
  obtain ⟨⟨⟨⟨-, z⟩, l⟩, v1⟩, v2⟩ := v
  obtain ⟨w, u⟩ := o.2 h B r rfl ⟨z, fun u v => b _ (mem_map_of_mem v)⟩ _ (cD d) rfl rfl id
  refine ⟨id, w, ?_, fun y => (f.nrg (id ▸ y)).elim⟩
  unfold Rg.Tr2; rw [id]; refine ⟨(congrArg φ v1).trans u, (congrArg φ v2).trans ?_⟩
  obtain ⟨-, ⟨-, -, e3, -, e4⟩, ⟨-, e5, -⟩, -⟩ := w
  rw [v2F_g f.2.2.1 (by rw [fs_len, l.1, o.1]) (by rw [fs_len, l.2, o.1]), ls_fs, ls_fs]
  erw [e3, e4, id]; erw [id] at e5
  exact congrArg _ (funext fun _ => Finset.sum_congr rfl fun q m => congrArg (· * _) ((fs_get ..).trans ((congrFun (fn_of e5).2 q).trans (if_pos (Finset.mem_range.1 m)))))
/-- THE OBJECT: header m = id, rank, key, root, accumulator -/
theorem vf_ok {e} (lt : t.length = 4) : let r := vρ h y R.C (uD R.key) (R.nb i) (R.ib i) i rank d e; let n := nm h y r (.ofNat 64 i :: .ofNat 64 rank :: (R.key.l ++ t ++ acc R.C (R.nb i) (R.ib i) e)) (cD d)
    vf h R.k y R.C (uD R.key) (R.nb i) (R.ib i) i rank d e = true → (∀ a ∈ asks y r, Has h B a) → Pa B [] n.m n.d → n.id = i ∧ R.Acc B n ∧ R.Tru n ∧ y.y.1.1.Ok r R B n := by
  intro r n v b p
  simp only [vf, Bool.and_eq_true] at v
  obtain ⟨id, w, u⟩ := verify_ok f o v.1.2 b
  refine ⟨id, ⟨id ▸ f.1.1, rfl, p, ?_, w.2.2.2 u⟩, u, w⟩
  have := decF_ok f.2.1 (by have := f.1.2.2.1; omega) f.2.2.2 v.2.1
  simp only [f3, φ_tab] at this
  have e0 : R.np i = np (R.nb i) (R.ib i) := by
    unfold Rg.np; split; swap; rfl
    have c := v.2.2; rw [(f.1.2.2.2.2 ‹_›).1] at c; exact max_eq_left (of_decide_eq_true c).1
  erw [id, Rg.Dec, e0, show n.m.drop 10 = acc R.C (R.nb i) (R.ib i) e from drop_left' (l₁ := R.key.l ++ t) (by rw [length_append, lt]; rfl)]
  refine fun _ => ⟨((if_pos (Nat.lt_succ_self _)).symm.trans this).trans (congrArg (mle · _) (R_cg fun i v => if_pos (Nat.lt_succ_of_lt v))), fun q => ?_⟩
  obtain ⟨a, z, l⟩ := f.1.2.2.2.2 q; have c := v.2.2; rw [a] at c; replace l : _ ≤ np (R.nb i) (R.ib i) := e0 ▸ l
  have := (congrArg φ (of_decide_eq_true c).2).symm.trans (RegionReader.valZ_eq z (by rw [f3, Array.size_map, Array.size_range]; omega))
  simp only [f3, φ_tab] at this
  exact ((if_pos (Nat.lt_succ_self _)).symm.trans this).trans (congrArg (mle · _) (R_cg fun i v => if_pos (by omega)))
omit f o
theorem has_pa {k : Leaf.Dg} {m : List K} (l : m.length ≤ 2048) (b : Has h B (k.l ++ m)) : Pa B [] m (cD (h k m 0).1) := by
  have e : ms (wi (k.l ++ m)) = m := take_of_length_le l
  have := Pa.nil b; simp only [WholeMessageStep.dg, xh, e] at this; exact this
theorem acc_eq {C nb ib e} (l : 3 * nA C nb ib ≤ (wrd e).size) : acc C nb ib e = NodeText.R (3 * nA C nb ib) fun j => .ofNat 64 (CompiledCircuits.wd ⟨e.toArray⟩ j) :=
  ext_getElem (by simp [acc, l]) fun j a b => by simp [acc, wrd, NodeText.R, wu_eq]; rfl
variable (h R) (V : ℕ → ℕ → Vr)
/-- the slot Vf of the design's node: V id rank = the verifier -/
def Vf (i rank : ℕ) : Leaf.Dg → List UInt8 → Bool := vf h R.k (V i rank) R.C (uD R.key) (R.nb i) (R.ib i) i rank
variable (e : List UInt8) (o : LedgerRules.Ops LedgerRules.ChainCircuits.W4) (g : Rgy) (one many : ℕ) (blk : Bool) (a : LedgerRules.ChainCircuits.W4) (ws : List (List LedgerRules.ChainCircuits.W4))
/-- values, calls and name of Check's run -/
def cρ : Env := let i := idH g one many blk ws; let rk := g.rk + 1 + blk.toNat; vρ h (V i rk) R.C (uD R.key) (R.nb i) (R.ib i) i rk (h g.ka (head e o g one many blk a ws) 0).1 e
def calls : List (List K) := (g.ka.l ++ head e o g one many blk a ws) :: asks (V (idH g one many blk ws) (g.rk + 1 + blk.toNat)) (cρ h R V e o g one many blk a ws)
def name : Nm := let m := head e o g one many blk a ws; nm h (V (idH g one many blk ws) (g.rk + 1 + blk.toNat)) (cρ h R V e o g one many blk a ws) m (cD (h g.ka m 0).1)
/-- the node's record fits the registry at the id i -/
def Top (i : ℕ) : Prop := Fine R i ∧ (∀ rk, (V i rk).Ok R i) ∧ g.key = uD R.key ∧ g.n = 10 + 3 * nA R.C (R.nb i) (R.ib i) ∧ g.n ≤ 2048
variable {h R V e o g one many blk a ws}
theorem head_len (l : 0 < g.n) : (head e o g one many blk a ws).length = g.n := by simp [head]; omega
/-- the root check on open words, pool and block form, any oracle -/
theorem checkW_ok (f : Top R V g (idH g one many blk ws)) (c : checkW h e o g one many (Vf h R V) blk a ws = true) (b : ∀ x ∈ calls h R V e o g one many blk a ws, Has h B x) :
    let n := name h R V e o g one many blk a ws; form o g blk a ws e = true ∧ n.id = idH g one many blk ws ∧ R.Acc B n ∧ R.Tru n := by
  obtain ⟨f, v, k, l, u⟩ := f; obtain ⟨c0, c⟩ := Bool.and_eq_true_iff.1 c
  have p := has_pa (by rw [head_len (by omega)]; exact u) (b _ (.head _))
  have q : head e o g one many blk a ws = .ofNat 64 (idH g one many blk ws) :: .ofNat 64 (g.rk + 1 + blk.toNat) :: (R.key.l ++ (LedgerRules.ChainCircuits.encW (o.H LedgerRules.ChainCircuits.DomainTagNumber.it [tree1 o ws, a])).l ++ acc R.C (R.nb (idH g one many blk ws)) (R.ib (idH g one many blk ws)) e) := by
    rw [acc_eq (by simp only [Vf, vf, Bool.and_eq_true, decide_eq_true_eq] at c; exact c.1.1.2), head, l, R_add]
    exact congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg₂ _ (by unfold LedgerRules.RecursiveRows.hdr; rw [k]; rfl) (R_cg fun j _ => by rw [LedgerRules.RecursiveRows.hdr, getD_eq_default _ _ (Nat.le_add_right 10 j), Nat.add_sub_cancel_left])))
  have := vf_ok f (v _) (t := (LedgerRules.ChainCircuits.encW (o.H LedgerRules.ChainCircuits.DomainTagNumber.it [tree1 o ws, a])).l) rfl c fun x m => b x (.tail _ m)
  rw [← q] at this; have := this p; exact ⟨c0, this.1, this.2.1, this.2.2.1⟩
/-- the root check on bytes -/
theorem check_ok {s} (f : ∀ i ∈ [g.top, one, many], Top R V g i) (c : check h e o g one many (Vf h R V) blk s = true) : ∃ a ws, parse s = some (a, ws) ∧ form o g blk a ws e = true ∧
    ∀ B, (∀ x ∈ calls h R V e o g one many blk a ws, Has h B x) → let n := name h R V e o g one many blk a ws; n.id = idH g one many blk ws ∧ R.Acc B n ∧ R.Tru n := by
  obtain ⟨x, p, c⟩ := (Option.any_eq_true ..).1 c
  exact ⟨_, _, p, (Bool.and_eq_true_iff.1 c).1, fun B b => (checkW_ok (f _ (by unfold idH; split_ifs <;> simp)) c b).2⟩
theorem digest_eq (l : 128 < g.n ∧ g.n ≤ 256) : (xof realC g.ka (head e o g one many true a ws) 0).1 = digest o g true a ws e := by
  have q : head e o g one many true a ws = NodeText.R g.n (LedgerRules.RecursiveRows.hdr o g true a ws e) := by obtain ⟨n, u⟩ : ∃ n, g.n = n + 1 := ⟨g.n - 1, by omega⟩; rw [head, u, R_succ]; rfl
  rw [xof_kh _ _ _ (by rwa [head_len (by omega)]), head_len (by omega), digest, fB_eq, q]; simp only [NodeText.R, Array.getD_eq_getD_getElem?, getElem?_toArray, getD_eq_getElem?_getD]
/-- the root check in the design's node, real BLAKE3 -/
theorem nodeR_ok {P p} (hh : h = xof realC) (f : Top R V g g.top) (l : 128 < g.n ∧ g.n ≤ 256) (c : nodeR o P g true e (Vf h R V) p = true) (b : ∀ x ∈ calls h R V e o g 0 0 true (anc o p) (opens o P p), B (wi x, xo realC (wi x))) :
    let n := name h R V e o g 0 0 true (anc o p) (opens o P p); n.id = g.top ∧ uD n.d = digest o g true (anc o p) (opens o P p) e ∧ R.Acc B n ∧ R.Tru n := by
  subst hh; simp only [nodeR, Bool.and_eq_true] at c
  have := checkW_ok (one := 0) (many := 0) (blk := true) f (Bool.and_eq_true_iff.2 ⟨c.1.2, by rw [digest_eq l]; exact c.2⟩) b
  exact ⟨this.2.1, digest_eq l, this.2.2⟩
#print axioms narrow_ok
#print axioms check_ok
#print axioms nodeR_ok
end RecursiveGate.RootCheck
