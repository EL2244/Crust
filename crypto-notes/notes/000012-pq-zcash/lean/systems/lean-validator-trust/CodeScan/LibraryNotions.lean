import Acceptance.Main
import CodeScan.FixedFiles
open ByteValidator
theorem ty : Joined theZ := ByteValidator.joined
example : theZ.Files = List ByteArray := rfl
example (c l r g bs) : theZ.run c l r g bs = ((Raws.of l).check c g).bind fun D => ((after theM c (Raws.of l).load g r bs).map (·.R)).map (·.wider D) := rfl
example : theZ.pass = SealLevels.pass ∧ theZ.dev = devOf ∧ theZ.X = PX ∧ theZ.ze = ZE.toList.take 16 ∧ theZ.wt = WC.toList ∧ theZ.tf = TF.toList ∧ theZ.om = CB.toList.take 26 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
example (c l) : theZ.ready c l = ready c (Raws.of l).load ∧ theZ.pay c l = payQ c (Raws.of l).load ∧ theZ.hm l = (Raws.of l).b0.k.hm ∧
  theZ.calls = PX.calls ∧ theZ.wrap = PX.wrap := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem e1 (c fl) (A : Coin → Adv) (T N : ℕ) : Pr (fun x : Coin × Tape T × (Fin N → Tape T) =>
  theZ.run c fl x.1 (Adv.G (A x.1) x.2.1 T) (Adv.blocks (A x.1) (.ofFn x.2.1)) ≠ none) ≤ T / 256 ^ 64 := fixed_game joined c fl A T N
def e2 U := @fixed_bounds theZ U joined
def e3 U := @fixed_empty theZ U joined
def e4 U := @set_bounds theZ U joined
#print axioms e1
#print axioms e2
#print axioms e3
#print axioms e4
