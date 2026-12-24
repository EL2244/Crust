import Vrf.Vole.Statement.QuantumHide
/-! # Tests for relations with free wires

An AES circuit with norm hints takes any hint at a zero byte, so a statement may have several witnesses with one key. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Nizk
/-- Let wires compute the prover's witness of s from its cut, and let one cut at most give wires that keep it and meet the relation.
Then a test computes the wires and evaluates the relation, whatever other witnesses s has. On one tree, wires rebuilds the witness
from its key. -/
def TestsOwn : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z G : Type) (V : Z → Type) (RG : G → Type) (wit : Wits R RG) s δ
  (wires : R.Say → Bits S.Label → Bits S.Wit), wit.Valid → Leaves (fun y => ∀ x ∈ y, wires x.2 (S.cut x.1) = x.1) (wit s) →
  let fits a δ := S.cut (wires a δ) = δ ∧ R.Holds (s, a) (wires a δ)
  (∀ a δ δ', fits a δ → fits a δ' → δ = δ') →
  wit.answer (V := V) (.test s δ) = (·.bind fun a => if fits a δ then some (wires a δ) else none) <$> wit.answer (.said s)
end Vrf.Vole
