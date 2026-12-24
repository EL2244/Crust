import RecursiveGate.WideRootExec
import RecursiveGate.RootCheck
import RecursiveGate.ChildClaims
import RecursiveGate.WideChild
/-! The root check for wide ids: the wide text with its evaluator is a verifier, so verify_ok and vf_ok hold for it. -/
set_option linter.deprecated false
open Finset
namespace RecursiveGate.RootCheck
open TowerProofs TowerField CompiledCircuits RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.ProductDecider
open LedgerRules.BackendDecider (Fs)
variable {k b : ByteArray}
theorem v1W_eq (h : kOk k = true) {N : Fr FF HiddenFolds.Cl} {lt} (e : ∀ q < 3, ∀ r < 16384, Mt k (fun _ => .empty) (q + 3) (r % 64 * 256 + r / 64) = N.Mb q r) (a) {g w v : Fs} (lg : g.size = lt + 15) (lw : w.size = 8) (lv : v.size = 64) :
    φ (v1W k a g w v) = ∑ c ∈ range 64, mle (ls w) (fun j => (wf N lt).M (φ a) (ls g) (j + 256 * c)) * φ v[c]! := by
  rw [← w1W_ip (g := 14) (b := 6) (s := 5) (by omega) e _ (by rwa [ls_len]) (by rwa [ls_len]), ip4 14 6 5 (eqT _) (trunc 64 _) (eqT _) fun q => List.getD _ q 0, v1W, eqF_eq, valK_eq h (g := 14) (n := 6 + 8) (by omega)]
  refine sum_congr rfl fun q m => congrArg₂ _ (by rw [← ls_get]; simp [ls, φ_mul, φ_1, φ_0, pow_two]) (sum_congr rfl fun x c => congrArg₂ _ ?_ (congrArg₂ _ (if_pos (mem_range.1 m)).symm (funext fun y => ?_)))
  · rw [φ_eq, List.reverse_drop, ls_len, lg, show lt + 15 - (lt + 1) = 14 by omega]; simp [ls, List.drop_take, List.take_take]
  · rw [φ_eq, trunc]; split; rfl; rw [φ_hi (by omega)]
/-- the evaluators give the true claim on the block rows, any kind of shape -/
theorem v1_ok {R : RecursiveGate.Rg} {r B n} {y : Vo} (o : Sx.Ok (R.sh n.id)) (ko : kOk R.k = true ∧ kwOk R.k = true) (u : y.Ok r R B n) : let i := n.id; let p := pt n.G (R.sh i)
    φ (if (R.sh i).isRight then v1W R.k (fE r y.al) (fs r y.gp) (fs r y.rl) (fs r y.s) else v1F R.k (fE r (g y.gp 0)) (fE r y.al) (fs r y.xz) (fs r y.rl) (fs r y.s)) =
      ∑ c ∈ range 64, mle p.rl (fun j => (if (R.sh i).isRight then (wf (R.fr i) ((R.s i).nb - 11)).M p.al p.gp else (R.fr i).M (p.gp.headD 0) p.al p.xz) (j + 256 * c)) * p.s c := by
  obtain ⟨-, ⟨⟨e1, -⟩, e2, e3, e4, -⟩, ⟨e5, -⟩, -⟩ := u; obtain ⟨-, l2, -, l4⟩ := pt_len n.G o; dsimp only at *; generalize pt _ _ = p at *
  rw [← e2, len_vs, ← fs_len r] at l4; rw [← e4, len_vs, ← fs_len r] at l2; have l6 := (fs_len r _).trans (fn_of e5).1
  rw [← e1, ← e2, ← e3, ← e4, ← sum_congr rfl fun j l => congrArg _ ((fs_get r ..).trans ((congrFun (fn_of e5).2 j).trans (if_pos (mem_range.1 l)))), ← ls_fs, ← ls_fs _ y.xz]; split <;> rename_i t
  · obtain ⟨w, q⟩ := Sum.isRight_iff.1 t; rw [← ls_fs]; exact v1W_eq ko.1 (fun j u x v => by rw [Mt_wide ko.2 u v _ w (fun _ _ _ => []) []]; simp only [Rg.kl, q, Sum.elim_inr]) _ (l4 t).1 l2 l6
  · obtain ⟨w, q⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 t); rw [v1F_n, show (vs r y.gp).headD 0 = φ (fE r (g y.gp 0)) by cases y.gp; exacts [(ev_Z (ρ := r)).symm, rfl], Rg.fr, Rg.kl, q]; exact v1_eq ko.1 (R.s n.id) _ _ _ l2 l6
theorem wide_ok {R : RecursiveGate.Rg} {i w} (q : R.sh i = .inr w) (o : w.ok) (un : Sx.un (.inr w) = none) (ko : kOk R.k = true ∧ kwOk R.k = true) (kk dm) : (wide R.k (textW kk (NodeText.sp w.s dm) (lq w.l0) (w.ls.map lq)) w.s.nb).Ok R i := ⟨by rw [Rg.s, q]; rfl, fun h B r hx z m d a b c => by
  have u := ver_wM (dm := dm) R (natOk (B := B) hx kk) o un a b (c ▸ q) {} z
  unfold wide textW nm run cells at *; dsimp only at *; generalize M.run _ {} = y at *; rw [List.map_map] at *
  have := v1_ok (by erw [c, q, Sx.Ok, un]; exact o) ko u; dsimp only at this; erw [c, if_pos (show (R.sh i).isRight from q ▸ rfl)] at this; exact ⟨u, this⟩⟩
#print axioms wide_ok
end RecursiveGate.RootCheck
