import RecursiveGate.RootStepWorld
import Region.FlatLeaf
/-! ONE STEP ON BYTES for the leaf with a region; the digest is ANY word. -/
namespace RecursiveGate.RootCheck
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.ProductDecider RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep List
open CompiledCircuits (Env)
def Vr.OkQ (y : Vr) (R : RecursiveGate.Rg) (i : ℕ) : Prop := ∀ h B rank d t e fb, let m := stm (uD R.key) i rank d; let r := ρ h (R.C i) y m (wrd e); let n := nmR h y r (.ofNat 64 i :: .ofNat 64 rank :: (R.key.l ++ t)) (cD d) true fb
  vfR h (R.s i).rx (R.C i) y m e = true → (∀ a ∈ asks y r, Has h B a) → n.id = i ∧ R.Tru n ∧ y.y.1.1.Ok r R B n
attribute [local irreducible] v1F v2F v3F fill Fx.V3 in
theorem leaf_q {R : RecursiveGate.Rg} {i w} (k : R.Ok) (m : i ∈ R.ids) (c : Sx.un (R.sh i) = some w) (g : w.s.rg = true) (f : cOkF (R.C i) (R.s i).zb (R.s i).nb = true) (kk dm) :
    (leaf R.k w.s.rx (textR kk (rq w.s.rx) (NodeText.sp w.s dm) (lq w.l0) (w.ls.map lq)) w.s.nb).OkQ R i := by
  have o := k.2.2 i m; have s : w.s = R.s i := (Sx.un_s c).1
  have q := o.2.1; rw [Sx.Ok, c] at q; replace q := And.intro ((if_pos g).mp q.1) q.2; have nr : (R.sh i).isRight = false := q.2.trans (by rw [q.1.2.1.2.1]; rfl)
  have hv := fun h B (r : Env) (n : Nm) hx (id : n.id = i) a b => ver_rM (dm := dm) (n := n) (ky := CompiledCircuits.FrameRows.v4 2) (xs := xs) R (natOk (h := h) (B := B) (r := r) hx kk) (id.symm ▸ c) ⟨q.1, id.symm ▸ nr, g⟩ a b {}
  unfold textR; generalize M.run _ {} = Y at hv ⊢
  intro h B rank d t e fb m' r n v b; have id : n.id = i := Nat.mod_eq_of_lt (by have := o.1.2.1; omega)
  simp only [vfR, verify, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at v; obtain ⟨⟨-, ⟨⟨⟨-, z⟩, l⟩, v1⟩, v2⟩, v3⟩ := v
  have u : Vo.Ok r R B Y.1.1 n := by rw [show n = ⟨_, _, _, _, _⟩ from congrArg (Nm.mk _ _ · _ _) (map_map ..)]; exact hv h B r n rfl id rfl rfl ⟨z, fun u v => b _ (mem_map_of_mem v)⟩ fb
  have a := v1_ok (id.symm ▸ o.2.1) ⟨k.1, k.2.1⟩ u
  have T : R.Tru n := by
    obtain ⟨-, ⟨⟨e1, -⟩, e2, e3, e4, e5⟩, ⟨e6, e7, -⟩, -⟩ := u; have l8 := (pt_len n.G o.2.1).2.1
    have wf := q.1.2.2.1; unfold Rg.Tru Rg.Tr2; dsimp only at *; rw [id] at *; rw [if_neg (by simp [nr])] at a; rw [s] at wf; generalize pt _ _ = P at *
    have l6 := (fs_len r _).trans (fn_of e6).1; rw [← e4, len_vs, ← fs_len r] at l8
    have ss : ∀ j ∈ Finset.range 64, φ (fs r _)[j]! = P.s j := fun j l => (fs_get r ..).trans ((congrFun (fn_of e6).2 j).trans (if_pos (Finset.mem_range.1 l)))
    obtain ⟨y3, _, y, y0, y'⟩ := map_eq_cons_iff.1 v3; obtain rfl := map_eq_nil_iff.1 y'
    refine ⟨⟨(congrArg φ v1).trans a, (congrArg φ v2).trans ?_⟩, fun _ => Eq.trans (by simp only [n, nmR, y]; rfl) ((congrArg φ y0).trans ((v3F_eq (S := R.s i) (mb := fun q r => mbL (R.kl i q r)) (Mg := (R.fr i).Mg) wf l8 l6).trans ?_))⟩
    · rw [v2F_g f (by rw [fs_len, l.1, ← s]; rfl) (by rw [fs_len, l.2, ← s]; rfl), ls_fs, ls_fs]; erw [e3, e5]
      exact congrArg _ (funext fun _ => Finset.sum_congr rfl fun q m => congrArg (· * _) ((fs_get ..).trans ((congrFun (fn_of e7).2 q).trans (if_pos (Finset.mem_range.1 m)))))
    all_goals simp only [ls_fs]; erw [e2, e4]
    · erw [e3, show φ (fE r _) = P.al from e1]; unfold Fx.V3; exact Finset.sum_congr rfl fun j l => congrArg _ (ss j l)
  exact ⟨id, T, u⟩
end RecursiveGate.RootCheck
namespace RecursiveGate.Gt
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.NodeText.WideChildren RecursiveGate.RootCheck
variable (g : Gt) (D : Finset (Rows.In × ChildLayoutSteps.Cell))
/-- each proof that the compiled leaf verifier accepts over a function that D shows, on calls that D holds, names ONE table; it meets rows and region (Rows) and shows the statement -/
def KnowsQ : Prop := ∀ c i w kk dm rank d t e, i ∈ g.R.ids → Sx.un (g.R.sh i) = some w → w.s.rg = true → CipherLift.Shows D c → let y := leaf g.R.k w.s.rx (textR kk (rq w.s.rx) (NodeText.sp w.s dm) (lq w.l0) (w.ls.map lq)) w.s.nb
  let m := stm (uD g.R.key) i rank d; let r := ρ (xof c) (g.R.C i) y m (wrd e); let n := nmR (xof c) y r (.ofNat 64 i :: .ofNat 64 rank :: (g.R.key.l ++ t)) (cD d) true []; let x := (g.R.s i).rx
  vfR (xof c) x (g.R.C i) y m e = true → (∀ a ∈ asks y r, WB c (CipherLift.Has D) (wi a, xo c (wi a))) → ∃! v, g.R.Named (· ∈ CipherLift.W D) n v ∧ (∀ k < 2 ^ ((g.R.s i).nb - RegionReader.s x), RegionReader.Holds x fun y => v (y + 2 ^ (8 + RegionReader.s x) * k)) ∧ g.Rows i (RegionReader.nar x v) ∧ Rg.Shows n (RegionReader.nar x v)
variable {g D} (t : g.ok = true)
include t
attribute [local irreducible] vfR asks nmR ρ WB addR rx textR leaf RegionReader.Holds RegionReader.nar shOf in
theorem knowsQ (h : g.R.Step (CipherLift.W D)) : g.KnowsQ D := fun c i w kk dm rank d s e m u z o v b => by
  have k : g.R.Ok := okR_ok (sp t).1; have z' : g.R.rg i = true := (congrArg Shp.rg (Sx.un_s u).1).symm.trans z; obtain ⟨y, l, rfl, q⟩ := row t m; obtain ⟨f, j, -⟩ := okB_id (okR_b (sp t).1) l
  obtain ⟨j, T, a⟩ := leaf_q k m u z j.1 kk dm _ (· ∈ CipherLift.W D) rank d s e [] v (fun a q => CipherLift.holds o (b a q)); replace a := a.2.2.2 T; clear T
  obtain ⟨r, -, e⟩ := k.reg m z'; replace r : g.wd y.id = false := by rw [wd, q]; exact f.2.2.2.2.1.symm.trans r
  generalize nmR _ _ _ _ _ _ _ = n at *; rw [← j] at m r z' e ⊢; obtain ⟨_, o, a⟩ := a
  obtain ⟨y, a, q⟩ := Lay.Ex.unbind (·.1) (show g.R.lay.Ex _ _ ((g.R.VN n.id).bind _) _ _ _ _ _ _ _ _ by rw [Rg.VN, if_pos m, Sx.VN_eq]; exact a)
  obtain ⟨tr, p, v, l⟩ := Lay.Good.acc h ⟨o, a⟩; have x : g.R.Named _ n v := ⟨tr, y, p, congrArg (·.1) q, l⟩
  have := Rg.opens (reads (fun _ _ => True) t) m x; simp only [rd, r, z', Bool.false_eq_true, if_false, if_true] at this
  exact ⟨_, ⟨x, by obtain ⟨_, _, -, -, r, -⟩ := x; rw [e] at r; exact r.2.2, this⟩, fun _ y => y.1.one h.1 k x⟩
theorem stepQ (Q : ℕ) : CipherLift.bun.ideal.Rare (¬ g.KnowsQ ·) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 132 + 2049 / 2 ^ 256 + 1 / 2 ^ 152) + (2049 / 2 ^ 256 + 4 / 2 ^ 256) * (Q ^ 2 / 2))) := CipherLift.Rare.imp (fun _ => mt (knowsQ t)) (CipherLift.step_rare (okR_ok (sp t).1) Q)
#print axioms stepQ
end RecursiveGate.Gt
