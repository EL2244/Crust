import UnpinnedLevels.UnpinnedChildVerifier
import RecursiveGate.VerifierCut
/-! The verifier of a shape with no seeded level, for any log of messages. -/
namespace RecursiveGate
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep
variable {ρ : Env} {B : ℕ → NodeText.Cu → Prop} (R : RecursiveGate.Rg)
attribute [local irreducible] Wp TowerProofs.mle Fr.cf Fr.M Fr.s6 Wf.M Finset.sum verUH
theorem ver_uM {Ms d ky xs w} {P : Hp} (O : P.Ok ρ B Ms) {n : Nm} (c : Sx.un (R.sh n.id) = some w) (k : w.okU ∧ (R.sh n.id).isRight = decide (w.s.k0 = 7)) (ng : ¬ w.s.rg = true) (z : SzU w) (a : R.key.l = vk ρ ky.l) (b : vk ρ xs = n.x) : let s := NodeText.sp w.s d; let L := lq w.l0; let l := w.ls.map lq
    Wp ρ B (verUL (qU w) w.s.gf s L l P (stp (sgU (qU w) w.s.gf s L l)) ky xs) fun y => y.1.Ok ρ R Ms ⟨n.m, n.d, y.2.map fun u => (vk ρ u.1, O.cl u.2.2), vk ρ y.1.v1.l, vk ρ y.1.v2.l⟩ := by
  have ly : R.ly n.id = w.shU 0 := by rw [Rg.ly, Sx.ly, c]; exact if_neg ng
  have s : R.s n.id = w.s := (Sx.un_s c).1.symm
  have fr : R.fr n.id = w.N (R.kl n.id) (fun _ => ProductDecider.Gm (R.C n.id)) (vk ρ xs) := by rw [Rg.fr, s]
  dsimp only; rw [show stp (sgU (qU w) w.s.gf (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq)) = steps (R.ly n.id).sg by rw [ly, sgU, flatMap_map, getLastD_map]; rfl, verUL]
  refine (ver_u (Y := R.lay) (x := n.id) O k.1 z _ (R.kl n.id) (fun _ => ProductDecider.Gm (R.C n.id)) (fun l => ⟨congrArg (route <| ·.d l) ly, (congrArg (·.w l) ly).trans (congrArg (fun a => getD (a :: _) l 0) ?_)⟩) (z5 b) (D4_of (y := ky.l) (a.symm.trans (append_nil _).symm))).mono fun y ⟨⟨r1, r2, r3⟩, p, q, t⟩ => ?_
  · show _ + 3 * w.s.zk.toNat = _ + ite (w.s.zk = true) _ _; cases w.s.zk <;> rfl
  unfold Vo.Ok Rg.Tru Rg.Tr2 Rg.cf; unfold TruU at t; unfold cfU at q t
  simp only [Rg.V, Sx.VL, pt, show ∀ G a b, Nm.id ⟨n.m, n.d, G, a, b⟩ = n.id from fun _ _ _ => rfl, c, fr, s, ← Sum.bnot_isRight, k.2, Option.elim, if_neg ng, Rg.st, r3, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨⟨r1, r2.trans b, rfl⟩, p, q, fun u => have ⟨e, _, o, x⟩ := t u.1; ⟨e, o, (b ▸ Hp.Ok.ex_map (fun o : Ov => o.1) x :)⟩⟩
end RecursiveGate
