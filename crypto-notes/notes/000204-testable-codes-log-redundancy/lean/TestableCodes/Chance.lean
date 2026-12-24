import Shared.LinearAlgebra.Estimates
import Shared.Probability.Basic
import Shared.Probability.Part

/-! # Three small facts about probabilities -/

namespace TestableCodes
open Finset

variable {Ω X Y : Type} {μ : Law Ω}

/-- If `φ` is nonnegative, and at least `c` on an event of probability `p`, then its mean is at least `p c`. -/
theorem mul_le_ex {E : Ω → Prop} {φ : Ω → ℝ} {p c : ℝ} (often : p ≤ μ.pr E) (hc : 0 ≤ c) (nonneg : ∀ ω, 0 ≤ φ ω)
    (large : ∀ ω, E ω → c ≤ φ ω) : p * c ≤ μ.ex φ := by
  classical
  calc p * c ≤ μ.ex fun ω => if E ω then c else 0 := by rw [Law.ex_ite, mul_zero, add_zero]; gcongr
    _ ≤ μ.ex φ := μ.ex_mono fun ω => by split_ifs with h; exacts [large ω h, nonneg ω]

/-- A random map under which two given points rarely collide is usually injective on a small set. -/
theorem pr_not_injOn_le [Finite X] {φ : Ω → X → Y} {S : Set X} {D : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (small : S.ncard ≤ D)
    (pairs : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → (μ.pr fun ω => φ ω z = φ ω z') ≤ ε) :
    (μ.pr fun ω => ¬S.InjOn (φ ω)) ≤ D ^ 2 * ε := by
  classical
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  rw [Set.ncard_coe_finset] at small
  have count : #S.offDiag ≤ D ^ 2 := by grw [offDiag_card, Nat.sub_le, sq, small]
  calc _ ≤ μ.pr fun ω => ∃ p ∈ S.offDiag, φ ω p.1 = φ ω p.2 := μ.pr_mono fun ω => by
        contrapose!
        exact fun apart z hz z' hz' same => not_not.1 fun ne => apart (z, z') (mem_offDiag.2 ⟨hz, hz', ne⟩) same
    _ ≤ #S.offDiag * ε := μ.pr_exists_mem_le_card_mul _ fun p hp =>
        have ⟨first, second, ne⟩ := mem_offDiag.1 hp
        pairs _ first _ second ne
    _ ≤ D ^ 2 * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast count) hε

/-- Disjoint blocks of a uniform string are independent. So if `j` of them are expected to succeed, then all of them
fail with probability at most `2 ^ -j`. -/
theorem pr_blocks_fail_le {β κ ι : Type} [Fintype β] [Finite κ] [Finite ι] [Finite Ω] [Nonempty Ω] {place : β × κ → ι}
    (disjoint : Function.Injective place) (E : (κ → Ω) → Prop) {j : ℕ}
    (often : j ≤ Fintype.card β * (unif (κ → Ω)).pr E) :
    ((unif (ι → Ω)).pr fun ω => ∀ b, ¬E fun k => ω (place (b, k))) ≤ 1 / 2 ^ j := by
  have blocks : (law fun (ω : ι → Ω) b k => ω (place (b, k))) = unif (β → κ → Ω) :=
    (law_comp (law_restrict disjoint) Function.curry).trans (law_bijective (Equiv.curry _ _ _).bijective)
  rw [pr_unif_comp blocks fun ω => ∀ b, ¬E (ω b), pr_unif_forall (¬E ·), Law.pr_not]
  calc _ ≤ Real.exp (-j) := (Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) _).trans (by gcongr)
    _ = 1 / Real.exp 1 ^ j := by rw [Real.exp_neg, ← Real.exp_nat_mul, mul_one, one_div]
    _ ≤ 1 / 2 ^ j := by gcongr; exact Real.exp_one_gt_two.le

end TestableCodes
