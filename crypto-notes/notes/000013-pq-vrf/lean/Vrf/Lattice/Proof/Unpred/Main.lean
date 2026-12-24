import Vrf.Lattice.Statement
import Vrf.Lattice.Proof.Unpred.Chain
import Vrf.Lattice.Proof.Unpred.Numbers
import Vrf.Lattice.Proof.Unpred.Page
/-! # Lemma 7 and the remark after it: theorems -/
namespace Vrf.Lattice.Unpred.Main
theorem redraw : Redraw := Unpred.redraw
theorem chain : Chain := Unpred.chain
theorem margins : Margins := Unpred.margins
theorem page : Page := Unpred.page
theorem clashes : Clashes cat1 (2⁻¹ ^ 1020) ∧ Clashes cat3 (2⁻¹ ^ 1530) ∧ Clashes cat5 (2⁻¹ ^ 2040) ∧ Clashes tight (2⁻¹ ^ 1020) :=
  ⟨chain _ _ margins.1, chain _ _ margins.2.1, chain _ _ margins.2.2.1, chain _ _ margins.2.2.2⟩
theorem both {P : Params} {e : ℕ} (h : Margin P e) (he : 170 ≤ e) : Unpredictable P e ∧ Tags P e :=
  (page P e h.prime.one_lt (chain P e h)).imp_right (· he)
theorem lemma7 : Lemma7 :=
  ⟨both margins.1 (by omega), both margins.2.1 (by omega), both margins.2.2.1 (by omega), both margins.2.2.2 (by omega)⟩
end Vrf.Lattice.Unpred.Main
