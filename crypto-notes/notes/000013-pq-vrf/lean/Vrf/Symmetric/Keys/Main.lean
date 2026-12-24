import Vrf.Symmetric.Keys.Statement
import Vrf.Symmetric.Keys.Proof.Algebra
import Vrf.Symmetric.Keys.Proof.Counter
import Vrf.Symmetric.Keys.Proof.Classical
import Vrf.Symmetric.Keys.Proof.OneCall
import Vrf.Symmetric.Keys.Proof.PlantLeaf
import Vrf.Symmetric.Keys.Proof.Hashed
/-! # Binding of keys: top theorems -/
namespace Vrf.Symmetric.Keys.Top

theorem exactAtZero : ExactAtZero := Keys.exactAtZero
theorem theoremA : TheoremA := Keys.theoremA
theorem theoremACounter : TheoremACounter := Keys.theoremACounter
theorem stacked : Stacked := Keys.stacked
theorem rowA : RowA := Keys.rowA
theorem rowB : RowB := Keys.rowB
theorem keyedCalls : KeyedCalls ∧ KeyedClassical := ⟨Keys.keyedCalls, keyedClassical⟩
theorem rowC : RowC := fun Ω τ b => ⟨rowC_even Ω τ b, rowC_classical τ b⟩
theorem rowD : RowD := fun Ω τ => ⟨rowD_hard Ω τ, rowD_classical τ⟩
theorem sumKey : SumKey := fun Ω S τ c => ⟨sumKey_even Ω S τ c, sumKey_classical τ c⟩
theorem modeHashed : ModeHashed := Keys.modeHashed
theorem twoCalls : TwoCalls := Keys.twoCalls
end Vrf.Symmetric.Keys.Top
