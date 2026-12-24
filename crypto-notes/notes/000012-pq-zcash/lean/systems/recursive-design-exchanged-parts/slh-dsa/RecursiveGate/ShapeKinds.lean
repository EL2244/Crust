import UnpinnedLevels.ExecutableRootVerifier
import RecursiveGate.WideRootCheck
import RecursiveGate.UnseededVerifier
import RecursiveGate.KeyRegistry
/-! Every kind of shape: the text of the hashed words is a verifier for the id, so verify_ok and vf_ok hold for all ids that are not flat. -/
namespace RecursiveGate.RootCheck
open TowerField CompiledCircuits RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider
theorem vr_if {k T n} (c : Prop) [Decidable c] : let y := (if c then wide else narrow) k T n; let f := T.1.1
    y.y = T ∧ y.n = n ∧ ∀ r, y.v1 r = if c then v1W k (fE r f.al) (fs r f.gp) (fs r f.rl) (fs r f.s) else v1F k (fE r (g f.gp 0)) (fE r f.al) (fs r f.xz) (fs r f.rl) (fs r f.s) := by split <;> exact ⟨rfl, rfl, fun _ => rfl⟩
theorem unp_ok {R : RecursiveGate.Rg} {i w} (q : Sx.un (R.sh i) = some w) (o : Sx.Ok (R.sh i)) (n : ¬ w.s.rg = true) (z : SzU w) (ko : kOk R.k = true ∧ kwOk R.k = true) (kk d) :
    ((if (R.sh i).isRight then wide else narrow) R.k (textU kk (qU w) w.s.gf (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq)) (R.s i).nb).Ok R i := by
  obtain ⟨e1, e2, e3⟩ := vr_if (k := R.k) (T := textU kk (qU w) w.s.gf (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq)) (n := (R.s i).nb) (R.sh i).isRight
  generalize (if (R.sh i).isRight then wide else narrow) _ _ _ = y at *
  refine ⟨e2, fun h B r hx s m t a b c => ?_⟩; subst c
  have u := ver_uM (d := d) R (natOk (B := B) hx kk) q (by rw [Sx.Ok, q] at o; exact ⟨(if_neg n).mp o.1, o.2⟩) n z a b {} (e1 ▸ s :)
  rw [e3, ← e1]; erw [← show y.y = M.run _ {} from e1] at u
  replace u : y.y.1.1.Ok r R B (nm h y r m t) := by rw [nm, cells, run, List.map_map]; exact u
  exact ⟨u, v1_ok o ko u⟩
attribute [local irreducible] shOf addR Sx.Ok text textW textU Vr.Ok in
theorem vrK_ok {key k S kids} (t : okR key k S kids = true) {s} (m : s ∈ S) (f : s.ib ≠ 0) (kk) : (vrK k kk s.e).Ok (rgOf key k S kids) s.id := by
  obtain ⟨a, -⟩ := okB_id (okR_b t) m; have ko := And.intro (okB_k (okR_b t)) (okB_sp (okR_b t)).2.2.1; have b := a.2.2.2.2.2; obtain ⟨-, o, z⟩ := shB_ok b; obtain ⟨r, e, n, -⟩ := shOf_s s.e
  have q : (rgOf key k S kids).sh s.id = shOf s.e := ((okB_rg (okR_b t) m).2.2 f).1; rw [vrK, textK, ← n]; by_cases p : s.e[3]! / 2 % 2 = 1
  · have u := Sx.pin (shOf_p p); rw [Sx.Ok, u] at o; rw [Sz, u] at z; rw [if_pos p] at e ⊢; rw [← e]; have v := @shOf_w s.e; generalize shOf s.e = x at *; cases x
    · rw [if_neg (of_decide_eq_false r.symm), if_neg (of_decide_eq_false r.symm)]; exact narrow_ok q z u ko.1 _ _
    · rw [if_pos (of_decide_eq_true r.symm), if_pos (of_decide_eq_true r.symm), ← (v p rfl).1, ← (v p rfl).2]; exact wide_ok q o u ko _ _
  · obtain ⟨w, u, e1, e2, e3, e4⟩ := shOf_u p b; have g : ¬ w.s.rg = true := Bool.eq_false_iff.1 ((Sx.un_s u).1 ▸ shOf_rg _); rw [Sz, u] at z; have := unp_ok ((congrArg Sx.un q).trans u) ((congrArg Sx.Ok q).mpr o) g ((if_neg g).mp z) ko kk (s.e[6]! / 2 ^ 32)
    rw [if_neg p, ← e1, ← e2, ← e3, ← e4]; simp only [Rg.s, q, r, decide_eq_true_eq] at this; exact this
#print axioms vrK_ok
end RecursiveGate.RootCheck
