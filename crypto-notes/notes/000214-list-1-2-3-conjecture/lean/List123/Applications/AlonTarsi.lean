import List123.Criterion
import List123.Statements

/-!
# Alon–Tarsi numbers (Corollary 6.4)

Every edge of a set `J` lies inside `N(J)`, so `|J| ≤ ρ |N(J)|`.
-/

open Finset

namespace List123

/-- **Corollary 6.4.** -/
theorem alon_tarsi_numbers : AlonTarsiNumbers := by
  intro K _ _ V E _ _ _ H ρ hH hρ A hA
  have count (J : Finset E) (hJ : J.Nonempty) : (2 * #J : ℝ) ≤ #(occurring A J) * ⌈2 * ρ⌉₊ := by
    have inside : J ⊆ ({e | H e ⊆ occurring A J} : Finset E) := fun e he =>
      mem_filter.2 ⟨mem_univ e, fun v hv => mem_occurring.2 ⟨e, he, (hA e v).2 hv⟩⟩
    obtain ⟨e, he⟩ := hJ
    have : (#J : ℝ) ≤ ρ * #(occurring A J) :=
      (Nat.cast_le.2 (card_le_card inside)).trans (hρ _ ((hH e).mono (mem_filter.1 (inside he)).2))
    calc (2 * #J : ℝ) ≤ #(occurring A J) * (2 * ρ) := by linarith
      _ ≤ #(occurring A J) * ⌈2 * ρ⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  simpa using hasMonomialDividing_of_count A (fun _ => 1) (fun _ => ⌈2 * ρ⌉₊) (fun _ => le_rfl) fun J hJ => by
    have : 2 * #J ≤ #(occurring A J) * ⌈2 * ρ⌉₊ := by exact_mod_cast count J hJ
    simp only [sum_const, smul_eq_mul]
    omega

end List123
