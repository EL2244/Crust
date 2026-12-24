import Vrf.Qrom.Proof.Played.Around
import Vrf.Qrom.Proof.Played.Reprogram
/-! # Counted players -/
namespace Vrf.Qrom
theorem playing : Plays ∧ Around ∧ Aside ∧ Layered ∧ Besides := ⟨plays, around, asides, layered, besides⟩
theorem larger : Larger := fun ι _ qs ds hs _ q d h _ hq hd hh hε u =>
  (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (u i) (work_nonneg ..)).trans ((Finset.sum_mul ..).ge.trans
    (mul_le_mul_of_nonneg_right (adds ι qs ds hs 0 q d h hq hd hh fun _ => le_rfl).1 hε))
theorem reprogramming : Reprograms := reprograms
end Vrf.Qrom
