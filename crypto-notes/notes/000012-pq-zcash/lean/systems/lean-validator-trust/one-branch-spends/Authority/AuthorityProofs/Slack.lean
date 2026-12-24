import Authority.Statement
import Authority.AuthorityProofs.Loose
import Validator.ValidatorProofs.Join
/-! The slack bound as the statement has it. -/
namespace ByteValidator
theorem slack (U : ℕ) : Pr (fun x : Wd 144 × (Fin U → Wd 47) => Slack x.1 fun u => (x.2 u).1 ++ [0]) ≤ U / 2 ^ 119 := by
  refine ((mean_eq _ inferInstance _).trans (P_unif _)).trans_le ?_
  by_cases h : U ≤ 2 ^ 250
  · rw [PolyMultLevels.Pr_swap]
    exact (loose_le (U := Fin U) ((Fintype.card_fin U).trans_le h) vk).trans_eq (by rw [Fintype.card_fin])
  · refine (PolyMultLevels.Pr_le_one _).trans ((one_le_div (by positivity)).2 ?_)
    exact_mod_cast (by omega : 2 ^ 119 ≤ U)
end ByteValidator
