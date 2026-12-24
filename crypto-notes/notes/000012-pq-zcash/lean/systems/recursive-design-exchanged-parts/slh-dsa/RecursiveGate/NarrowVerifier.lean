import RecursiveGate.NarrowVerifierText
import RecursiveGate.VerifierCut
import RecursiveGate.WholeMessageLayer
import RecursiveVerifier.LayerVerifierRun
import RecursiveVerifier.VerifierTrace
/-! Narrow children: the text is a verifier, for any registry and shape. -/
namespace RecursiveGate
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {Ms} {P : Hp} (O : P.Ok ρ B Ms) (R : Rg) (xs : List Tm)
/-- the layer for the id that the statement names -/
def layerOk : (layer P (steps (R.ly ((gk xs 5).v ρ).toNat).sg) xs).Ok ρ B := O.whole R.lay ((gk xs 5).v ρ).toNat fun m z h e => by
  have a := congrArg (·.getD 5 0) e; have b := h _ (.head _)
  simp only [getD, getElem?_drop, getElem?_take, Nat.reduceLT, if_true] at a
  rw [v_xr, v_gk] at b; exact congrArg BitVec.toNat (a.trans (BitVec.xor_eq_zero_iff.1 b))
theorem ver_n {o S dm} {P : List Tm → Hp} (O : ∀ xs, (P xs).Ok ρ B (WB ρ.c (B o))) (h : Fit S) (un : Sx.un (.inl S) = none) : Ver ρ R B o (.inl S) (verN P (NodeText.sp S dm)) := fun ky xs => by
  have id : ∀ {n : Nm}, vk ρ xs = n.x → ((gk xs 5).v ρ).toNat = n.id := fun e => by rw [v_gk, e]; rfl
  by_cases q : R.sh ((gk xs 5).v ρ).toNat = .inl S; swap
  · exact (wp_any _).mono fun _ _ m d _ e u => (q (id e ▸ u)).elim
  have ly : R.ly ((gk xs 5).v ρ).toNat = S.sh 0 := by rw [Rg.ly, q, Sx.ly, un]; rfl
  rw [verN, show stp (NodeText.sp S dm).sg = steps (R.ly _).sg by rw [ly]; simp only [Shp.sh, Tag.segs, Nat.add_sub_cancel_left]; rfl, verL]
  wp (WideChildren.wp_ver (Ω := layerOk (O xs) R xs) h (by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> rw [ly]; rfl; swap; rfl; swap; rfl
      show _ + 3 * S.zk.toNat = _ + ite (S.zk = true) _ _; cases S.zk <;> rfl) (fun q r => mbL (kr R.k q r)) ky xs).and
    (wp_trace (Ω := layerOk (O xs) R xs) (Hist := fun t G => G = (O xs).hist t ∧ Tw.k0 t = ky ∧ D4 ρ (Tw.st t) = (G.map fun y => (y.2 0).lo).getLastD (D4 ρ ky))
      (fun t m f u G s a => ⟨_, s.2.1, by rw [a.1]; exact s.2.2.2.1.symm, s.2.2.1.trans a.2.1, by rw [map_append]; exact s.2.1.2.symm.trans getLastD_concat.symm⟩)
      ky (fun t i => ⟨(congrArg (map _) i.2.2.2).symm, i.1, congrArg _ i.2.1⟩) h.2.2.2.2.2.1 xs) with y, ⟨⟨f, lw, ⟨i, -⟩, t, e, i0, k⟩, G, ⟨g1, g2, g3⟩, -, g4, p1, p2, p3, p4, p5, p6, p7⟩
  wp wp_need _ with -, ns
  refine .pure fun m d a b c => ⟨G, ?_⟩
  have ky' : D4 ρ ky = R.key := D4_of (y := ky.l) (e := []) (a.symm.trans (append_nil _).symm)
  have st : D4 ρ (Tw.st y.2.2.2) = R.st ⟨m, d, G, vk ρ y.1.v1.l, vk ρ y.2.2.1.l⟩ := g3.trans (congrArg _ ky')
  have r := i.1 (by rw [g2]; exact ky'); rw [← g1, of_decide_eq_true ns, st] at r
  have ac := fun Mg v1 v2 => (Hp.Ok.Kp.acc _ i0 ky' (k Mg v1 v2)).1
  rw [← g1] at ac
  generalize ((gk xs 5).v ρ).toNat = j at q r ac id; cases id b
  have hs : fn ρ y.1.s = _ := (fn_of p7).2
  unfold Vo.Ok Rg.Tru Rg.Tr2 Rg.V Rg.cf Rg.fr Rg.kl Rg.s
  simp only [show Nm.id ⟨m, d, G, vk ρ y.1.v1.l, vk ρ y.2.2.1.l⟩ = Nm.id ⟨m, d, [], vk ρ y.1.v1.l, vk ρ y.2.2.1.l⟩ from rfl, q, Sx.VL, un, Option.elim, Sum.elim_inl, Sum.isRight_inl, Bool.false_eq_true, false_and, if_false, one_mul, _root_.id]
  rw [show pt G (.inl S) = ⟨ev ρ y.1.mu, ev ρ y.1.al, [ev ρ y.1.z], vs ρ y.1.xz, vs ρ y.1.rl, vs ρ y.2.1, _⟩ by rw [p1, p2, p3, p4, p5, p6, pt, un]; rfl]
  refine ⟨⟨r, g4.trans b, st ▸ rfl⟩, ⟨⟨rfl, (fn_vs ..).trans (by rw [f.sel]; rfl)⟩, rfl, rfl, rfl, rfl⟩, ⟨p7, (vs_eq _).trans (by rw [f.cf.1]; exact R_cg f.cf.2), fun _ => f.s6⟩, fun ⟨u, _⟩ => ⟨e, ?_⟩⟩
  rw [← show vk ρ xs = Nm.x ⟨m, d, G, _, _⟩ from b]
  exact ac _ (u.1.trans (Finset.sum_congr rfl fun c l => by rw [hs, TowerProofs.trunc, if_pos (Finset.mem_range.1 l)]; rfl)) u.2
#print axioms ver_n
end RecursiveGate
