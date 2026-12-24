import RecursiveGate.HonestWideColumns
import RecursiveGate.HonestNamedTable
/-! The honest log, wide shapes: full honest trees under the roots of an accepted run name the committed table. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep
open ChildLayoutSteps (Cell)
theorem cn_rounds {σ C} (π : Cell → Option C) (m st) : ∀ n rs (s : σ), Cnt (IP.rounds π m st n rs s) n
  | 0, _, _ => rfl
  | n + 1, _, _ => fun _ => cnt_chal fun _ => cn_rounds π m st n _ _
theorem cn_frontW (P : Wf KK FF Cell) (e : P.N.r6.length = 6) (x) : Cnt (P.frontW dE x) (P.N.nb + P.lt + 32 + 1) := cnt_chal fun c => by
  rw [show P.N.nb + P.lt + 32 = 0 + 1 + 8 + 1 + (0 + (P.lt + 15) + 1 + 1) + (P.N.r6.drop 3 ++ OracleLayers.kr c.2.2 (P.N.nb + 2)).length by rw [List.length_append, List.length_drop, OracleLayers.kr_len, e]; omega]
  refine Cnt.bind (fun _ => Cnt.bind (fun _ _ => ?_) ?_) (cn_er ..)
  · dsimp only [IP.check]; split; exacts [cnt_chal fun _ => Cnt.bind (fun _ _ => cnt_chal fun _ => cn_ret _) (cnt_sr ..), trivial]
  · exact fun _ => cnt_chal fun _ _ => cnt_chal fun _ => Cnt.bind (fun _ => cn_ret _) (cn_rounds ..)
variable {G : Sg} {h : Hv} {s : Shp} {w : Shw}
theorem tc_opw {α} {o : α} (r) : ∀ {n : Ln} {de l A v c W b ρ} {φ : s.pn.Ow → α}, h.OfL s G (n :: r) l c → Tc G ((s.pn.opwK (r.map (·.lw dE)) (n.lw de) l A v).bind fun k => .ret (φ k)) W b (c + 2) ρ o →
    (∀ j ≤ r.length, ρ[j]? = some (h.rt (l + 1 + j))) ∧ o = φ (h.cl (n :: r) l, fun j => (iK (h.sd.getD (2 * j) 0), iK (h.sd.getD (2 * j + 1) 0)), h.g) := by
  induction' r with m r ih <;> rintro n de l A v c W b ρ φ ⟨f1, f2, f⟩ t <;> simp only [List.map_cons, List.map_nil, Pn.opwK, ask, IOP.bind, then_bind, readF_bind, bind3] at t <;>
    obtain ⟨q, _, _, u, _, _, rfl, e1, t⟩ := tc_sr _ t <;> obtain ⟨_, _, _, e2, e, t⟩ := tc_chal t <;> replace t := tc_s t <;> rw [IP.andThen] at t <;> obtain ⟨_, _, _, e3, -, t⟩ := tc_chal t <;> rw [IP.andThen] at t <;>
    obtain ⟨_, t⟩ := tc_rd _ t <;> rw [gd e2, ← e1 (List.getElem?_eq_some_iff.1 e2).1] at f2 <;> rw [Hv.cl, f1, ← u]
  · cases e; rw [Hv.OfL, gd e2, gd e3] at f
    exact ⟨fun j v => by cases Nat.le_zero.1 v; exact congrArg some f2.symm, (tc_end t).symm.trans (congrArg₂ (fun a b => φ (_, a, b)) (funext fun j : Fin (s.r + 1) => by have : j.1 < s.r + 1 := j.2; rw [f.1 (2 * j) (by omega), f.1 (2 * j + 1) (by omega)]) f.2.symm)⟩
  · exact (ih (φ := fun k => φ (q.1 :: k.1, k.2)) f t).imp_left fun a j v => by cases j; exact congrArg some f2.symm; rw [← add_assoc, add_right_comm]; exact a _ (Nat.le_of_succ_le_succ v)
theorem Rg.named_ofW {R : Rg} {B n t L} (k : R.Ok) (e : R.sh n.id = .inr w) (pn : w.s.lv = []) (l : w.s.R ≤ 2 ^ w.l0.R) (hc : ¬ sig.Col B) (np : ∀ e, B e → dg e ≠ R.key) (f : h.Of w n.G) (c : ColsW h w t L)
    (p : ∀ j < w.ls.length + 2, Full B ((w.sh 0).t j) ((w.sh 0).d j) (L j) (h.rt j)) (r : RowsW w.s (R.kl n.id) (ProductDecider.Gm (R.C n.id)) n.x (tvW w t)) (a : R.Acc B n) : R.Named B n (tvW w t) := by
  obtain ⟨i, -, -, -, _, _, a⟩ := a
  have un : Sx.un (.inr w) = none := Sx.pin pn
  have ly : R.ly n.id = w.sh 0 := by rw [Rg.ly, e, Sx.ly, un]; rfl
  have o : w.ok := by have := (k.2.2 _ i).2.1; rwa [e, Sx.Ok, un] at this
  obtain ⟨y, a, g⟩ := Lay.Ex.unbind (·.1) (show R.lay.Ex _ _ ((R.VN n.id).bind _) _ _ _ _ _ _ _ _ by rw [Rg.VN, if_pos i, Sx.VN_eq]; exact a)
  obtain ⟨tr, u, v, -⟩ := acc2 (one_of _ (by simp only [ly, Shw.sh, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons, List.mem_replicate]; simp)) np a [] [] rfl rfl rfl fun _ k => .start (k.2 rfl) k.1
  rw [Rg.VN, if_pos i, e] at v
  simp only [Sx.VN, un, Option.elim_none, Sum.elim_inr, Shw.VN, Pn.VWK, IOP.bind, then_bind, bind3] at v
  obtain ⟨_, _, -, d, ρ, x, e0, v⟩ := v
  obtain ⟨z, _, _, _, v⟩ := tc_cn (cn_frontW _ r6_ok.1 _) v; obtain ⟨_, z⟩ := z (by omega)
  have nb := o.2.2.2.1.2.2
  rw [show _ + (_ + 32 + 1) = 2 * w.s.nb + 21 + 2 by simp; omega] at v; obtain ⟨q, rfl⟩ := tc_opw _ f.2 v
  have g : _ = n.x := congrArg Prod.fst g
  refine ⟨_, _, ⟨.send u.1, u.2⟩, g, by rw [Rg.s, e, g]; exact r, ?_⟩
  rw [e, Sx.Tb, un]; refine tbW_of o l c (fun j m X b => ?_) ⟨rfl, fun j => by simp only [Fin.ofNat_val_eq_self], rfl⟩
  obtain ⟨y, y1, y2⟩ := Option.map_eq_some_iff.1 (show (roots tr)[j]?.map (fun z => w4 (ms z) 4) = some (h.rt j) by
    rw [← List.getElem?_map, x]; cases j; exacts [by rw [f.1, show n.G.getD 1 default = _ from gd z, e0 (List.getElem?_eq_some_iff.1 z).1]; rfl, (q _ (by omega)).trans (by rw [add_comm])])
  rw [Fmt.tabs, roots, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, y1]
  exact (R.lay.fmt.tab_iff hc).2 ⟨_, by dsimp only; rw [ly, y2]; exact p j m X b, by dsimp only; rw [ly]⟩
#print axioms Rg.named_ofW
end RecursiveGate
