import QuantumEntropy.Penalty
import QuantumEntropy.SecondSample

/-!
# Twenty-eight systems suffice (Section 7.2)

Take a second sample of a and b with c and d held fixed, imitating only twelve sets of labels, and then run the argument of Zhang
and Yeung. The one other entropy in their expression, that of cd, enters through (6.6).
-/

namespace QuantumEntropy
open Finset Label Sum

/-- The twelve sets of labels that have to be imitated, (7.3). -/
def needed : Finset (Finset Label) :=
  {{a}, {b}, {c}, {d}, {a, b}, {a, c}, {a, d}, {b, c}, {b, d}, {a, c, d}, {b, c, d}, {a, b, c, d}}

/-- The arrangement of Figure 4: a₂d₂ inside a₂c₂d₂, b₂c₃ inside b₂c₃d₃, the pair a₃b₃, and a₁b₁c₁d₁ with the other six
sets nested inside it. -/
def economicalLayout : Layout (familySize · / 2) {c, d} needed where
  slot W v :=
    if W = {a, d} ∨ W = {a, c, d} then 2
    else if W = {b, c} ∨ W = {b, c, d} then (if v = b then 2 else 3)
    else if W = {a, b} then 3
    else 1
  tested := by decide +kernel
  laminar := by unfold Laminar; decide +kernel
  singleton_mem := by decide +kernel

/-- **The argument of Zhang and Yeung, with errors.** Apply Lemma 2.1 with the second sample a′ as the fifth system. Replacing
the entropies by those of the originals costs 14 errors for the first sample, 48 for the second and 30 for their independence. -/
theorem IsSecondSample.zhangYeung {S : Finset (Label ⊕ Label) → ℝ} {h : Finset Label → ℝ} {err : ℝ}
    (sample : IsSecondSample {c, d} needed S h err) (basic : Basic S) (empty : h ∅ = 0) : 0 ≤ ZY h a b c d + 92 * err := by
  have five := basic.five_systems_collected (a := inl a) (b := inl b) (c := inl c) (d := inl d) (e := inr a) (by decide)
  have first := sample.first
  have second (Y : Finset Label) (sub : Y ⊆ {c, d} := by decide) (mem : {a} ∪ Y ∈ needed := by decide) :=
    abs_le.1 (sample.second {a} (by decide) Y sub mem)
  have seconds := And.intro (And.intro (second ∅) (second {c})) (And.intro (second {d}) (second {c, d}))
  have independent := sample.independent.trans (basic.condEntropy_anti (Y := {inl c, inl d, inr a}) (by decide) (by decide))
  rw [show ({c, d}ᶜ : Finset Label) = {a, b} by decide, show (univ : Finset Label) = {a, b, c, d} by decide] at independent
  simp only [needed, forall_mem_insert, mem_singleton, forall_eq, abs_le] at first
  simp only [primed, unprimed, image_insert, image_singleton, image_empty, card_empty, card_singleton,
    show ({c, d} : Finset Label).card = 2 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at first seconds independent
  simp only [ZY, info, condInfo, condEntropy, union_empty] at five seconds independent ⊢
  simp only [insert_eq, union_assoc, union_comm, union_left_comm] at five first seconds independent ⊢
  casesm* _ ∧ _
  linarith

theorem originals_eq_image (W : Finset Label) : originals W = W.image original := by
  revert W
  decide +kernel

/-- The inequality with the largest term ε of the penalty in place of the penalty. -/
theorem zhangYeung_of_copies (ρ : State System) {ε : ℝ} (copies : CopiesUpTo ρ.entropy ε) :
    0 ≤ ZY ρ.entropy (original a) (original b) (original c) (original d) + 92 * 388 * ε := by
  refine le_of_forall_pos_le_add fun slack pos => ?_
  obtain ⟨N, ω, -, sample⟩ := exists_secondSample economicalLayout (t := 4) (err := 388 * ε + slack / 92) (by decide) (by decide)
    (by decide) ρ copies (by rw [show Fintype.card Label = 4 from rfl]; push_cast; linarith)
  have basic : Basic (ω.entropy · / N) := by simpa only [inv_mul_eq_div] using ω.basic.smul (inv_nonneg.2 N.cast_nonneg)
  simp only [originals_eq_image] at sample
  have bound := sample.zhangYeung basic ρ.basic.empty
  simp only [ZY, info, condInfo, condEntropy, image_union, image_singleton, image_empty] at bound ⊢
  linarith

theorem inequality_holds : InequalityHolds := fun ρ => by
  obtain ⟨nonneg, copies⟩ := penalty_dominates Label familySize (by decide) ρ
  unfold penalizedZY
  linarith [zhangYeung_of_copies ρ copies]

end QuantumEntropy
