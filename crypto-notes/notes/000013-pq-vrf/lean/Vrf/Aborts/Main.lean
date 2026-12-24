import Vrf.Aborts.Proof.Sharp
/-! # Fiat-Shamir with aborts: the bound holds -/
namespace Vrf.Aborts
theorem claim : Claim := by
  intro Z X Y Req S Vd W V _ _ point shown E first rest F G sim good ε e η₁ η₂ hidden q d h n hE hh c calls e0 h₁ h₂ he only
  have main := sharp hE hh c calls e0 h₁ h₂ he only
  have := Qrom.work_nonneg q d h
  have ν : (hidden.card + 1 : ℝ) ≤ 2 * hidden.card + 1 := by linarith [Nat.cast_nonneg (α := ℝ) hidden.card]
  exact ⟨main.1.trans (by gcongr; norm_num), fun z => (main.2 z).trans (by gcongr)⟩
end Vrf.Aborts
