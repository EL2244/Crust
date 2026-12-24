import RecursiveGate.UnseededVerifier
import RecursiveGate.NarrowVerifier
import Region.RegionChildVerifier
/-! THE CHILD'S VERIFIER, any kind of shape: narrow or wide, with a seeded last level or none, or with a region. -/
namespace RecursiveGate
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep
variable {P : List Tm → Hp} {ρ : Env} {B : ℕ → NodeText.Cu → Prop} (R : RecursiveGate.Rg)
attribute [local irreducible] Wp TowerProofs.mle Fr.cf Fr.M Fr.s6 Wf.M Finset.sum verUH
def verP (x : Shp ⊕ Shw) (d : ℕ) (P : List Tm → Hp) : Leaf.D Tm → List Tm → M Vo := (Sx.un x).elim (x.elim (fun S => verN P (NodeText.sp S d)) fun w => verWT (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq) P) fun w =>
  if w.s.rg then verRT (rq w.s.rx) (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq) P else verUT (qU w) w.s.gf (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq) P
def verX (x : Shp ⊕ Shw) (d : ℕ) (P : List Tm → Hp) (ky : Leaf.D Tm) (xs : List Tm) : M Vo := do let y ← verP x d P ky xs; need (y.vr.length = (Sx.s x).rg.toNat); pure y
theorem ver_x {o d x} (O : ∀ xs, (P xs).Ok ρ B (WB ρ.c (B o))) (h : Sx.Ok x) (z : Sz x) : VerX ρ R B o x (verX x d P) := fun ky xs => by
  have f : (Sx.s x).rg = false → Ver ρ R B o x (verP x d P) → _ := fun r v => (v ky xs).mono fun y k m d fb a b c => (k m d a b c).imp fun G (k : y.Ok ρ R (WB ρ.c (B o)) ⟨m, d, G, vk ρ y.v1.l, vk ρ y.v2.l⟩) =>
    show y.Ok ρ R (WB ρ.c (B o)) ⟨m, d, G, vk ρ y.v1.l ++ fb, vk ρ (y.v2.l ++ y.vr.flatMap E.l)⟩ from ⟨k.1, k.2.1, k.2.2.1, fun t => k.2.2.2 ⟨t.1, fun u => nomatch r.symm.trans ((congrArg (fun x => (Sx.s x).rg) c).symm.trans u)⟩⟩
  refine Wp.bind ?_ fun y k => (wp_need _).bind fun _ l => .pure ⟨of_decide_eq_true l, k⟩
  obtain ⟨e, ⟨s, rfl, k⟩ | ⟨w, rfl, k⟩⟩ | ⟨w, e, k⟩ | ⟨w, e, k⟩ := h.cases <;> rw [Sz, e] at z <;> rw [verP, e] at f ⊢
  · exact f (Sx.no_rg e) (ver_n R O z e)
  · exact f (Sx.no_rg e) (ver_w R O k e)
  · rw [Option.elim, if_neg k.2.2] at f ⊢
    exact f ((Sx.un_s e).1 ▸ Bool.eq_false_iff.2 k.2.2) fun ky xs => (LayerHistory.imp (h := fun n : Nm => R.key.l = vk ρ ky.l ∧ vk ρ xs = n.x ∧ R.sh n.id = x) fun _ h => ver_uM R (O xs) (h.2.2 ▸ e) ⟨k.1, h.2.2 ▸ k.2.1⟩ k.2.2 ((if_neg k.2.2).mp z) h.1 h.2.1).bind fun _ h => .pure fun m d a b c => ⟨_, h ⟨m, d, [], [], []⟩ ⟨a, b, c⟩⟩
  · rw [Option.elim, if_pos k.2.2]
    exact (LayerHistory.imp (h := fun n : Nm => R.key.l = vk ρ ky.l ∧ vk ρ xs = n.x ∧ R.sh n.id = x) fun _ h => ver_rM R (O xs) (h.2.2 ▸ e) (h.2.2 ▸ k) h.1 h.2.1).bind fun _ h => .pure fun m d fb a b c => ⟨_, h ⟨m, d, [], [], []⟩ ⟨a, b, c⟩ fb⟩
#print axioms ver_x
end RecursiveGate
