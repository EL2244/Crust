import StatelessSigner.RepeatedParameters
/-! Joint SM-TCR against the single games. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
section
variable {C P Tw Msg Val St ι : Type} (cls : Msg → ι) (i : ι)
noncomputable def SQ.only : SQ Tw Msg Msg → SQ Tw Msg Msg
  | .chal τ M => if cls M = i then .chal τ M else .coll τ M
  | q => q
/-- Targets of other members go to the collection oracle. -/
noncomputable def Two.only (B : Two C P Tw Msg Msg Val St (Tw × Msg)) : Two C P Tw Msg Msg Val St (Tw × Msg) where
  b1 c := (B.b1 c).mapQ (SQ.only cls i)
  b2 := B.b2
theorem tcr_joint [Fintype C] [Fintype P] [Fintype ι] (Th : P → Tw → Msg → Val) (dom : Tw → Msg → Prop)
    (hd : ∀ τ M M', dom τ M → dom τ M' → cls M = cls M') (B : Two C P Tw Msg Msg Val St (Tw × Msg)) :
    tcr Th dom B ≤ ∑ i, tcr Th (fun τ M => dom τ M ∧ cls M = i) (B.only cls i) := by
  refine le_trans (pr_mono fun ω ⟨M, a, b, c, d⟩ => ⟨cls M, ?_⟩) (pr_exists _)
  have e : orc (Th ω.1) (Th ω.1) ∘ SQ.only cls (cls M) = orc (Th ω.1) (Th ω.1) := by
    funext q; cases q <;> simp only [Function.comp, SQ.only]; split_ifs <;> rfl
  simp only [Two.only, mapQ_spec, e]
  exact ⟨M, List.mem_map.2 ⟨_, a, if_pos rfl⟩, ⟨b, rfl⟩, ⟨c, hd _ _ _ c b⟩, d⟩
end
end HashSigs.MarkingChances
