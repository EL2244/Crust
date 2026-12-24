import Region.LeafValues
import Region.RegionChildVerifier
import RecursiveGate.WideRootCheck
/-! For a flat object with a region: the bytes pass the test, so the run is accepted and its three claims are true. -/
namespace RecursiveGate.RootCheck
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.ProductDecider RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep List
open CompiledCircuits (Env)
/-- the name as a parent has it; g: with the free words fb and v3 -/
def nmR (h : Orc) (y : Vr) (r : Env) (m : List K) (d : TowerProofs.Rows.D) (g : Bool) (fb : List K) : Nm := let f := y.y.1.1
  ⟨m, d, cells h (run y r), vk r f.v1.l ++ if g then fb else [], vk r (f.v2.l ++ if g then f.vr.flatMap E.l else [])⟩
def Vr.OkR (y : Vr) (R : RecursiveGate.Rg) (i : ℕ) : Prop := ∀ h B rank d t e fb, let m := stm (uD R.key) i rank d; let r := ρ h (R.C i) y m (wrd e); let n := nmR h y r (.ofNat 64 i :: .ofNat 64 rank :: (R.key.l ++ t)) (cD d) true fb
  vfR h (R.s i).rx (R.C i) y m e = true → (∀ a ∈ asks y r, Has h B a) → Pa B [] n.m n.d → n.id = i ∧ R.Acc B n ∧ R.Tru n ∧ y.y.1.1.Ok r R B n
attribute [local irreducible] v1F v2F v3F fill Fx.V3 in
theorem leaf_ok {R : RecursiveGate.Rg} {i w} (k : R.Ok) (m : i ∈ R.ids) (c : Sx.un (R.sh i) = some w) (g : w.s.rg = true) (f : cOkF (R.C i) (R.s i).zb (R.s i).nb = true) (kk dm) :
    (leaf R.k w.s.rx (textR kk (rq w.s.rx) (NodeText.sp w.s dm) (lq w.l0) (w.ls.map lq)) w.s.nb).OkR R i := by
  have o := k.2.2 i m; have s : w.s = R.s i := (Sx.un_s c).1
  have q := o.2.1; rw [Sx.Ok, c] at q; replace q := And.intro ((if_pos g).mp q.1) q.2; have nr : (R.sh i).isRight = false := q.2.trans (by rw [q.1.2.1.2.1]; rfl)
  have hv := fun h B (r : Env) (n : Nm) hx (id : n.id = i) a b => ver_rM (dm := dm) (n := n) (ky := CompiledCircuits.FrameRows.v4 2) (xs := xs) R (natOk (h := h) (B := B) (r := r) hx kk) (id.symm ▸ c) ⟨q.1, id.symm ▸ nr, g⟩ a b {}
  unfold textR; generalize M.run _ {} = Y at hv ⊢
  intro h B rank d t e fb m' r n v b p; have id : n.id = i := Nat.mod_eq_of_lt (by have := o.1.2.1; omega)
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
  exact ⟨id, ⟨id.symm ▸ m, rfl, p, fun y => (y (id.symm ▸ (o.1.2.2.2.2.2.2.2.1 ((congrArg Shp.rg s).symm.trans g)).2)).elim, u.2.2.2 T⟩, T, u⟩
#print axioms leaf_ok
end RecursiveGate.RootCheck
