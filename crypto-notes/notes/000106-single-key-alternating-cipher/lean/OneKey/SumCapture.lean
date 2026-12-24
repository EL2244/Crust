import OneKey.FullChains

/-!
# The sum-capture theorem, in the terms of the statements
-/

namespace OneKey
open Cryptography Equiv Finset

theorem sum_capture_theorem : SumCaptureTheorem := fun n q μ K _ ψ ψ' D few hD hψ hψ' => by
  classical
  refine le_trans (le_of_eq (ex_idealWorld _)) (le_trans (Law.pr_mono (unif (World (Option Empty) (Block n))) ?_)
    (sum_capture (budget := budgets q 0) (D := D) (by simp) (Option.forall.2 hD) (none, true) few hψ hψ'))
  rintro ω ⟨V, U, many⟩
  refine ⟨V, U, lt_of_eq_of_lt (by rw [mul_right_comm _ (#V : ℝ), mul_right_comm _ (#V : ℝ)]; rfl) (many.trans_le ?_)⟩
  rw [captured, Nat.cast_le, ← card_sigma]
  refine card_le_card_of_injOn (fun t => ⟨t.1, t.2.2.1, t.2.2.2.1⟩) ?_ ?_
  · rintro ⟨k, a, u, v, b⟩ ht
    obtain ⟨start, learns, stop, rfl, rfl⟩ := (mem_filter.1 ht).2
    exact mem_sigma.2 ⟨mem_univ k, mem_filter.2 ⟨learns.mem_table, by simpa using start, stop⟩⟩
  · rintro ⟨k, a, u, v, b⟩ ht ⟨k', a', u', v', b'⟩ ht' eq
    obtain ⟨-, -, -, rfl, rfl⟩ := (mem_filter.1 ht).2
    obtain ⟨-, -, -, rfl, rfl⟩ := (mem_filter.1 ht').2
    obtain ⟨rfl, eq⟩ := Sigma.mk.inj eq
    obtain ⟨first, rfl⟩ := Prod.mk.inj (eq_of_heq eq)
    rw [(ψ k).injective first]

end OneKey
