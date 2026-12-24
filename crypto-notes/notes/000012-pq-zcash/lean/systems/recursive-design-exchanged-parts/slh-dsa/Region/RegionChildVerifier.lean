import Region.AcceptedRun
import Region.RegionChildCall
import RecursiveGate.WideChild
/-! THE REGION CHILD: its text is a verifier in the sense of the interface. -/
namespace RecursiveGate
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → NodeText.Cu → Prop}
def rq (d : ByteArray) : WideChildren.Rq := ⟨RegionReader.s d, RegionReader.b0 d, RegionReader.b1 d⟩
attribute [local irreducible] TowerProofs.mle Finset.sum Finset.prod Fx.M3 RegionReader.s RegionReader.M2 in
theorem ver_rM (R : RecursiveGate.Rg) {Ms dm ky xs} {w : Shw} {P : Hp} (O : P.Ok ρ B Ms) {n : Nm} (c : Sx.un (R.sh n.id) = some w) (k : w.okR ∧ (R.sh n.id).isRight = false ∧ w.s.rg = true) (a : R.key.l = vk ρ ky.l) (b : vk ρ xs = n.x) :
    let q := rq w.s.rx; let s := NodeText.sp w.s dm; let L := lq w.l0; let l := w.ls.map lq
    Wp ρ B (verRL q s L l P (stp (sgR s L l)) ky xs) fun y => ∀ fb, y.1.Ok ρ R Ms ⟨n.m, n.d, y.2.map fun u => (vk ρ u.1, O.cl u.2.2), vk ρ y.1.v1.l ++ fb, vk ρ (y.1.v2.l ++ y.1.vr.flatMap E.l)⟩ := by
  obtain ⟨k, nr, rg⟩ := k; have ly : R.ly n.id = w.shR 0 := by rw [Rg.ly, Sx.ly, c]; exact if_pos rg
  have kk : D4 ρ ky = R.key := D4_of (y := ky.l) (a.symm.trans (append_nil _).symm)
  have s : R.s n.id = w.s := (Sx.un_s c).1.symm
  have fr : R.fr n.id = w.N (R.kl n.id) (fun _ => ProductDecider.Gm (R.C n.id)) (vk ρ xs) := by rw [Rg.fr, s]
  obtain ⟨⟨⟨q, -, ⟨-, f1, f2, f3, f4⟩, -⟩, -⟩, ⟨r6, -, lm, nb, -⟩, -, g1, g2, -, g3⟩ := id k
  unfold verRL; dsimp only
  rw [show sgR (NodeText.sp w.s dm) (lq w.l0) (w.ls.map lq) = (R.ly n.id).sg by rw [ly, sgR, sgW, flatMap_map]; rfl, map_map]
  wp wp_need _ with -, z; replace z := of_decide_eq_true z
  wp wp_verR (Ω := O.whole R.lay n.id (z5 b)) (q := rq w.s.rx) (w := w) (dm := dm) (fun q r => mbL (R.kl n.id q r)) ⟨⟨f1, f2, f3, by dsimp only at f4; omega, q.2.1, z.1⟩, k.chain, k.zk, r6, lm⟩ ⟨⟨by omega, g1⟩, Nat.le_add_right .., g3⟩ z.2
    (lvs _ _ _ _ fun j t => by rw [zero_add]; exact ⟨congrArg (route <| ·.d j) ly, congrArg (·.w j) ly⟩) xs ky with ⟨f, rw, v2, e⟩, ⟨⟨i, h⟩, t, u, t0, ⟨v, m, s1, s2, s3⟩, hv⟩
  wp wp_need _ with -, l; wp wp_cs i .. with _, a0; wp wp_tie .. with -, b0; wp wp_cs i .. with _, a1; wp wp_tie .. with -, b1; wp wp_cs i .. with _, a2; wp wp_tie .. with -, b2; wp wp_cs i .. with _, a3; wp wp_tie .. with -, b3
  wp wp_cs i .. with _, a6; wp wp_tie .. with -, b5; wp wp_cs i .. with _, a7; wp wp_tie .. with -, b6
  wp wp_cs i .. with _, a8; wp wp_rp i .. with _, a9; wp wp_tie .. with -, b7; wp wp_tie .. with -, b8
  obtain ⟨r1, ⟨_, r2⟩, r3⟩ := reach s2 s3 R.key
  rw [s1.2.2.2.1, show O.hist t = [] from congrArg (map _) t0.2.2.2] at r2; rw [s1.2.2.1, t0.1] at r1
  simp only [vs_app, vs_take, vs_drop, a0, a1, a2, a3, a6, a7, a8, a9] at b0 b1 b2 b3 b5 b6 b7; replace b0 := (cons.inj b0).1; replace b1 := (cons.inj b1).1; replace b2 := (cons.inj b2).1
  replace b8 := b8.trans (ms_eq O _ 64); generalize hs : dE _ = sv at b8
  have ep : pt (O.hist e) (R.sh n.id) = ⟨NodeText.ev ρ f.mu, NodeText.ev ρ f.al, NodeText.ev ρ f.z :: (vs ρ f.rs).take (RegionReader.s w.s.rx), vs ρ f.xz, vs ρ f.rl, vs ρ rw, sv⟩ := by
    rw [pt, c, Option.elim, if_pos rg, ptR, h.mu, b0, b2, show take (RegionReader.s w.s.rx) _ = _ from b3, b5, b6, b7, ← hs, b1]; rfl
  have sm : ∀ F : ℕ → FF, ∑ c ∈ Finset.range 64, F c * sv c = ∑ c ∈ Finset.range 64, F c * fn ρ f.s c := fun F => Finset.sum_congr rfl fun j m => congrArg _ ((congrFun (fn_of b8).2 j).trans (if_pos (Finset.mem_range.1 m))).symm
  have lt : ((vs ρ f.rs).take (RegionReader.s w.s.rx)).length = RegionReader.s w.s.rx := by simp [h.len, g1]
  refine .pure fun fb => show Vo.Ok _ _ _ _ ⟨_, _, O.hist e, _, _⟩ from ?_; unfold Vo.Ok Rg.Tru Rg.Tr2 Rg.cf Rg.rg Rg.fx Fx.V3
  simp only [Rg.V, Sx.VL, show ∀ G a b, Nm.id ⟨n.m, n.d, G, a, b⟩ = n.id from fun _ _ _ => rfl, c, fr, s, Option.elim, Rg.st, r3, ep, rg, nr, if_true, Bool.false_eq_true, false_and, if_false, one_mul, true_and, and_true, headD_cons, tail_cons, take_of_length_le lt.le, true_imp_iff, sm]
  refine ⟨⟨of_decide_eq_true l ▸ i.1 (r1 ▸ kk), r2 ▸ b, rfl⟩, ⟨(fn_vs ..).trans (by rw [h.sel]; rfl), by simp only [vs_cons, vs_take]; rfl⟩, ⟨b8, by rw [vs_eq, h.cf.1]; exact R_cg h.cf.2, fun _ => h.s6⟩, fun ⟨⟨c1, c2⟩, c3⟩ => ⟨[], ?_⟩⟩
  have := (Hp.Ok.Kp.acc O t0 kk ((O.whole R.lay n.id (z5 b)).map (·, ([] : List K)) (hv (fun x q r => mgL (256 * w.s.zb) (ProductDecider.Gm (R.C n.id) q r)) (RegionReader.M2 w.s.rx) ⟨c1, c3⟩ c2))).1
  rw [Pn.VW_eq, bind3, b] at this; rw [Shw.VR, bind3]; exact this
#print axioms ver_rM
end RecursiveGate
