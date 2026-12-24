import CircuitMinimization.Definitions
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Circuit.Bridge

/-! # Few functions have small circuits -/

namespace CircuitMinimization
open Complexity Finset

/-- **Counting circuits.** If b bits suffice to name a wire, then at most 2^((b + 2)(2s + 1)) functions have size s. -/
theorem few_small_functions {n s b : ℕ} (names : n + 2 + s ≤ 2 ^ b) :
    ∃ F : Finset (TruthTable n), (∀ f, f ∈ F ↔ HasCirc f s) ∧ #F ≤ 2 ^ ((b + 2) * (2 * s + 1)) := by
  classical
  obtain ⟨A, few, all⟩ := exists_finset_inSize (Fin n) s
  refine ⟨univ.filter (HasCirc · s), by simp, ?_⟩
  calc _ ≤ #A := card_le_card_of_surjOn (fun g x => F2.ofBool (g fun i => F2.toBool (x i))) fun f small =>
        ⟨fun x => F2.toBool (f fun i => F2.ofBool (x i)),
          all _ ((mem_filter.1 small).2.comp_proj (by fun_prop)).toBool.inSize, by simp⟩
    _ ≤ _ := few
    _ ≤ _ := by rw [Fintype.card_fin, pow_mul]; exact Nat.pow_le_pow_left (by rw [pow_add]; omega) _

end CircuitMinimization
