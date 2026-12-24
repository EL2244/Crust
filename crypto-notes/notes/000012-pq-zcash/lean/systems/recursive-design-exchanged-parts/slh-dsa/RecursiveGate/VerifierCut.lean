import RecursiveGate.Interface
import RecursiveGate.VerifierHandOff
import RecursiveVerifier.TextRunVanishing
/-! The cut between the verifiers' texts and the node's text. -/
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.NodeText CompiledCircuits
variable (ρ : Env) (R : Rg)
def Vo.Ok (B : Log Wi ChildLayoutSteps.Cell) (y : Vo) (n : Nm) : Prop := let i := n.id; let p := pt n.G (R.sh i)
  (R.lay.Run B i (steps (R.ly i).sg).length n.G (R.st n) ∧ (n.G.headD default).1 = n.x ∧ (R.st n).l = vk ρ y.st.l) ∧ ((ev ρ y.al = p.al ∧ ev ρ y.a2 = p.al ^ 2) ∧ vs ρ y.gp = p.gp ∧ vs ρ y.xz = p.xz ∧ vs ρ y.rl = p.rl ∧ vs ρ y.rw = p.rw) ∧
  (vs ρ y.s = Rn 64 p.s ∧ vs ρ y.cf = Rn 32 (R.cf i p) ∧ ((R.sh i).isLeft → ev ρ y.s6 = (R.fr i).s6 (p.gp.headD 0) ∧ ev ρ y.s6 ≠ 0)) ∧ (R.Tru n → ∃ e, R.lay.Acc B i (R.V i) n.G (n.x, e))
/-- v key statement is a verifier's text for the shape S, its calls owned by o -/
def Ver (B : ℕ → Cu → Prop) (o : ℕ) (S : Shp ⊕ Shw) (v : Leaf.D Tm → List Tm → M Vo) : Prop := ∀ ky xs, Wp ρ B (v ky xs) fun y => ∀ m d, let n := fun G => (⟨m, d, G, vk ρ y.v1.l, vk ρ y.v2.l⟩ : Nm)
  R.key.l = vk ρ ky.l → vk ρ xs = (n []).x → R.sh (n []).id = S → ∃ G, y.Ok ρ R (WB ρ.c (B o)) (n G)
/-- any kind of shape: fb = free words, vr = [v3] of a region -/
def VerX (B : ℕ → Cu → Prop) (o : ℕ) (S : Shp ⊕ Shw) (v : Leaf.D Tm → List Tm → M Vo) : Prop := ∀ ky xs, Wp ρ B (v ky xs) fun y => y.vr.length = (Sx.s S).rg.toNat ∧ ∀ m d fb, let n := fun G => (⟨m, d, G, vk ρ y.v1.l ++ fb, vk ρ (y.v2.l ++ y.vr.flatMap E.l)⟩ : Nm)
  R.key.l = vk ρ ky.l → vk ρ xs = (n []).x → R.sh (n []).id = S → ∃ G, y.Ok ρ R (WB ρ.c (B o)) (n G)
end RecursiveGate
