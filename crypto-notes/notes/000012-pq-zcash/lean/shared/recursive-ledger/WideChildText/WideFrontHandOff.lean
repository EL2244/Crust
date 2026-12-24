import WideChildText.WideCallFreeParts
import RecursiveVerifier.TextClosing
import RecursiveVerifier.WideVerifier
/-! What the wide front of the text hands on, in terms of the wide weights. -/
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf Finset
open TowerProofs (mle)
open TowerProofs.HiddenFolds (ek Cl)
variable (ρ : Env) (N : Fr FF Cl) (lt : ℕ) (f : Fv)
/-- the table that the front returns -/
noncomputable def tabW (y : ℕ) : FF := (vs ρ f.rl).prod * (wf N lt).Ag (ev ρ f.mu) (ev ρ f.al) (vs ρ f.xz) y +
  ∑ j ∈ range 64, ((if j < 32 then ev ρ f.g0 else ev ρ f.g1) * (TowerProofs.eqT (vs ρ f.rl) (y % 2 ^ 8) * (wf N lt).ω (ev ρ f.z) (vs ρ f.x) (y / 2 ^ 8))) ^ 2 ^ j
/-- the two claims are true -/
def V1W : Prop := ev ρ f.v1 = ∑ b ∈ range 64, mle (vs ρ f.rl) (fun j => (wf N lt).M (ev ρ f.al) (vs ρ f.x) (j + 256 * b)) * fn ρ f.s b
def V2W (rw : List E) (v2 : E) : Prop := ev ρ v2 = mle (vs ρ rw) fun y => ∑ q ∈ range 32, (wf N lt).cf (ev ρ f.mu) (ev ρ f.al) (vs ρ f.xz) q * mle ((vs ρ f.xz).drop 6) (N.Mg q · y)
structure FvOk : Prop where
  xz : f.xz.length = lt + 19
  rl : f.rl.length = 8
  s : f.s.length = 64
  x : f.x.length = lt + 15
  a8 : ev ρ f.a8 = ev ρ f.al ^ 8
  s0 : ev ρ f.s0 = (vs ρ f.rl).prod
  lag : fn ρ f.lag = TowerProofs.trunc 256 (lcW.lag 8 (ev ρ f.z))
  cf : f.cf.length = 32 ∧ ∀ q < 32, fn ρ f.cf q = (wf N lt).cf (ev ρ f.mu) (ev ρ f.al) (vs ρ f.xz) q
  sel : vs ρ f.sel = [0, 0, 0, ev ρ f.al, ev ρ f.al ^ 2, 1]
end RecursiveVerifier.NodeText
