import EarlyWarning.Definitions.Hardness
import EarlyWarning.Search.Distinguishers
import Shared.Probability.Triangular

/-! # A distinguisher for the first `k + J` rows is a distinguisher for whole instances -/

noncomputable section
namespace EarlyWarning.Hybrid
open Matrix

def topRow : TopRow → Row := Sum.map id (Fin.castLE (by norm_num [J_eq]))

theorem topRow_injective : Function.Injective topRow := Function.injective_id.sumMap (Fin.castLE_injective _)

def topRows (x : ParityCheck × Syndrome) : TopRows := (x.1.submatrix topRow .inl, fun i => x.2 (topRow i))

theorem isWiring_topRows : IsWiring topRows := .prodMk (.matrix fun _ _ => IsWiring.id.fst.entry _ _) (by fun_prop)

theorem distinguishes_topRows (D : TopRows → Law Bool) (v : ℕ) :
    distinguishes (fun x => D (topRows x)) v = |(χ v).ex (acceptsSyndrome D) - acceptsUniform D| := by
  have uniform := law_submatrix (Ω := 𝔽) topRow_injective (Function.injective_id (α := Fin k))
  rw [distinguishes, Law.ex_comm, acceptsUniform, ex_unif_pair, ← ex_unif_comp uniform]
  refine congrArg₂ (|· - ·|) (Law.ex_congr _ fun e => ?_) (Law.ex_congr (unif _) fun X => ?_)
  · rw [acceptsSyndrome, ← ex_unif_comp uniform]
    refine Law.ex_congr (unif _) fun X => congrArg (fun x => (D x).pr (· = true)) (Prod.ext rfl (funext fun i => ?_))
    rw [topRows, parityCheck_mulVec]
    cases i <;> rfl
  · exact ex_unif_comp (law_restrict topRow_injective) fun u => (D (X.submatrix topRow id, u)).pr (· = true)

end EarlyWarning.Hybrid
