import RecursiveGate.WideChildText
import RecursiveGate.LayerHistory
import WideChildText.WideVerifierRun
/-! THE WIDE CHILD: its text is a verifier in the sense of the interface. -/
namespace RecursiveGate
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep
attribute [local irreducible] Wp
variable {P : List Tm → Hp} {ρ : Env} {B : ℕ → NodeText.Cu → Prop}
theorem lvs {H : Hl} {Ω : H.Ok ρ B} {S : Shp} : ∀ (ls : List Ln) n l W, (∀ j t, Ω.Lv (l + j) (((n :: ls).map (·.d) ++ [S.d1]).getD j 0) t ((W :: ls.map (fun n : Ln => 3 * 2 ^ n.R) ++ [3 * 2 ^ S.kk]).getD j 0)) → Lvs Ω S ls n l W
  | [], _, _, _, h => ⟨h 0 _, h 1 _⟩
  | _ :: r, _, l, _, h => ⟨h 0 _, lvs r _ _ _ fun j t => Nat.add_right_comm l j 1 ▸ h (j + 1) t⟩
attribute [local irreducible] TowerProofs.mle Fr.cf Wf.M Finset.sum in
theorem ver_wM (R : RecursiveGate.Rg) {Ms dm ky xs} {w : Shw} {P : Hp} (O : P.Ok ρ B Ms) (k : w.ok) (un : Sx.un (.inr w) = none) {n : Nm} (a : R.key.l = vk ρ ky.l) (b : vk ρ xs = n.x) (c : R.sh n.id = .inr w) : let s := NodeText.sp w.s dm; let L := lq w.l0; let l := w.ls.map lq
    Wp ρ B (verWL s L l P (stp (sgW s L l)) ky xs) fun y => y.1.Ok ρ R Ms ⟨n.m, n.d, y.2.map fun u => (vk ρ u.1, O.cl u.2.2), vk ρ y.1.v1.l, vk ρ y.1.v2.l⟩ := by
  have ly : R.ly n.id = w.sh 0 := by rw [Rg.ly, c, Sx.ly, un]; rfl
  have kk : D4 ρ ky = R.key := D4_of (y := ky.l) (a.symm.trans (append_nil _).symm)
  have fr : R.fr n.id = w.N (R.kl n.id) (fun _ => ProductDecider.Gm (R.C n.id)) (vk ρ xs) := by simp only [Rg.fr, Rg.s, c]; rfl
  unfold verWL; dsimp only
  rw [show sgW (NodeText.sp w.s dm) (lq w.l0) (w.ls.map lq) = (R.ly n.id).sg by rw [ly, sgW, flatMap_map]; rfl, map_map]
  wp wp_need _ with -, z
  wp wp_verW (Ω := O.whole R.lay n.id (z5 b)) k (of_decide_eq_true z) (lvs _ _ _ _ fun j t => by rw [zero_add]; exact ⟨congrArg (route <| ·.d j) ly, congrArg (·.w j) ly⟩) (R.kl n.id) xs ky with ⟨f, rw, v2, e⟩, ⟨⟨-, i⟩, t, t0, ⟨v, m, u, s1, s2, s3, mu⟩, h⟩
  wp wp_need _ with -, l; wp wp_cs i .. with _, a1; wp wp_tie .. with -, b1; wp wp_cs i .. with _, a2; wp wp_tie .. with -, b2; wp wp_cs i .. with _, a3; wp wp_cs i .. with _, a4; wp wp_tie .. with -, b3
  wp wp_cs i .. with _, a5; wp wp_tie .. with -, b4; wp wp_cs i .. with _, a6; wp wp_rp i .. with _, a7; wp wp_tie .. with -, b5; wp wp_tie .. with -, b6
  obtain ⟨r1, ⟨q, r2⟩, r3⟩ := reach s2 s3 R.key; obtain ⟨h, hv⟩ := h fun _ => ProductDecider.Gm (R.C n.id)
  rw [s1.2.2.2.1, show O.hist t = [] from congrArg (map _) t0.2.2.2] at r2; rw [s1.2.2.1, t0.1] at r1
  replace mu : NodeText.ev ρ f.mu = cn (O.hist e) 1 4 ^ 2 ^ (w.s.nb + 2) := r2 ▸ mu _ s2.2.1
  simp only [vs_app, vs_take, vs_drop, a1, a2, a3, a4, a5, a6, a7] at b1 b2 b3 b4 b5; replace b1 := (cons.inj b1).1
  replace b6 := b6.trans (ms_eq O (2 * w.s.nb + 22) 64)
  have ep : pt (O.hist e) (.inr w) = ⟨NodeText.ev ρ f.mu, NodeText.ev ρ f.al, vs ρ f.x, vs ρ f.xz, vs ρ f.rl, vs ρ rw, dE ((O.hist e).getD (2 * w.s.nb + 22) default).1⟩ := by rw [mu, b1, b2, b3, b4, b5, pt, un]; rfl
  refine .pure (show Vo.Ok _ _ _ _ ⟨_, _, O.hist e, _, _⟩ from ?_); unfold Vo.Ok Rg.Tru Rg.Tr2 Rg.cf
  simp only [Rg.V, Rg.s, show ∀ G a b, Nm.id ⟨n.m, n.d, G, a, b⟩ = n.id from fun _ _ _ => rfl, c, fr, Sx.VL, un, Option.elim, Rg.st, r3, ep, Sum.isRight_inr, if_true, Sum.elim_inr, true_and, and_true]
  exact ⟨⟨of_decide_eq_true l ▸ i.1 (r1 ▸ kk), r2 ▸ b, rfl⟩, (fn_vs ..).trans (by rw [h.sel]; rfl), ⟨b6, by rw [vs_eq, h.cf.1]; exact R_cg h.cf.2, nofun⟩, fun ⟨⟨c1, c2⟩, _⟩ =>
    ⟨[], (b ▸ (Hp.Ok.Kp.acc O t0 kk (hv (c1.trans (Finset.sum_congr rfl fun j m => congrArg _ ((congrFun (fn_of b6).2 j).trans (if_pos (Finset.mem_range.1 m))).symm)) c2)).1 :)⟩⟩
theorem ver_w (R : RecursiveGate.Rg) {o dm} {w : Shw} (O : ∀ xs, (P xs).Ok ρ B (WB ρ.c (B o))) (k : w.ok) (un : Sx.un (.inr w) = none) : Ver ρ R B o (.inr w) (verWT (NodeText.sp w.s dm) (lq w.l0) (w.ls.map lq) P) := fun ky xs =>
  (LayerHistory.imp (h := fun n : Nm => R.key.l = vk ρ ky.l ∧ vk ρ xs = n.x ∧ R.sh n.id = .inr w) fun _ h => ver_wM R (O xs) k un h.1 h.2.1 h.2.2).bind fun _ h => .pure fun m d a b c => ⟨_, h ⟨m, d, [], [], []⟩ ⟨a, b, c⟩⟩
#print axioms ver_w
end RecursiveGate
