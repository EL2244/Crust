import AdviceCollisions.Reduction.Independent
import Shared.Quantum.Switching

/-!
# A small range costs only a factor of two

Zhandry's lemma merges the positions of a random table into a few classes. It changes the mean of a function of low degree by a
small fraction of the function's largest value. Step 2 of Section 5.2 needs a relative error, since its mean is exponentially
small. The paper gets that from Markov's inequality for polynomials. We first merge the positions in the way that makes the mean
largest, and apply Zhandry's lemma from there.
-/

noncomputable section
namespace AdviceCollisions
open Shared.Quantum
variable {X C R R' : Type} (μ : Law C) (Φ : (X → C) → ℝ)

/-- The mean of `Φ` on a random table in which the positions with the same image under `g` share one entry. -/
def mergedMean [Finite R] (g : X → R) : ℝ := (μ.iid R).ex fun c => Φ (c ∘ g)

/-- It matters only which positions are merged. -/
theorem mergedMean_congr [Finite R] [Finite R'] {g : X → R} {g' : X → R'} (same : ∀ a b, g a = g b ↔ g' a = g' b) :
    mergedMean μ Φ g = mergedMean μ Φ g' := by
  let onto := Set.rangeFactorization g
  have spec := Set.apply_rangeSplitting g
  have injective : (g' ∘ Set.rangeSplitting g).Injective := fun r s eq => Subtype.ext (spec r ▸ spec s ▸ (same _ _).2 eq)
  rw [show g' = (g' ∘ Set.rangeSplitting g) ∘ onto from funext fun x => (same _ _).1 (spec (onto x)).symm]
  exact (ex_iid_comp μ Subtype.val_injective fun c => Φ (c ∘ onto)).trans (ex_iid_comp μ injective fun c => Φ (c ∘ onto)).symm

variable [Finite X] [Fintype R] [Nonempty R] {Φ} {d : ℕ}

/-- Zhandry's lemma, for a merging that no other one beats. -/
theorem exists_merge_further (degree : DegreeIn (fun c : X → C => c) d Φ) (nonneg : ∀ c, 0 ≤ Φ c)
    (large : 8 * d ^ 3 ≤ Fintype.card R) {best : X → X} (le_best : ∀ e : X → X, mergedMean μ Φ e ≤ mergedMean μ Φ best) :
    ∃ g : X → R, mergedMean μ Φ best ≤ 2 * mergedMean μ Φ (g ∘ best) := by
  rcases le_or_gt (mergedMean μ Φ best) 0 with zero | pos
  · exact ⟨fun _ => Classical.arbitrary R, zero.trans (mul_nonneg zero_le_two (Law.ex_nonneg _ _ fun _ => nonneg _))⟩
  have low : DegreeIn (fun e : X → X => e) d fun e => mergedMean μ Φ (e ∘ best) := .ex _ fun c _ =>
    (degree.comp (table' := fun e : X → X => e) (g := fun e : X → X => c ∘ e ∘ best) (m := 1) fun x =>
      ⟨{best x}, by simp, fun _ _ same => congrArg c (same _ (Finset.mem_singleton_self _))⟩).mono (mul_one d).le
  have close := abs_ex_collapseBy_sub_le (R := R) (ν := law fun π : Equiv.Perm X => ⇑π)
    (fun σ => law_comp (law_mul_right σ) fun π : Equiv.Perm X => ⇑π) (low.map (· / mergedMean μ Φ best) fun _ _ => add_div _ _ _)
    (fun _ => div_nonneg (Law.ex_nonneg _ _ fun _ => nonneg _) pos.le) fun _ => (div_le_one pos).2 (le_best _)
  have before (π : Equiv.Perm X) : mergedMean μ Φ (π ∘ best) = mergedMean μ Φ best := mergedMean_congr μ Φ (by simp)
  have after (g : X → R) (π : Equiv.Perm X) : mergedMean μ Φ ((π ∘ collapseBy g) ∘ best) = mergedMean μ Φ (g ∘ best) :=
    mergedMean_congr μ Φ (by simp [collapseBy_eq_iff])
  simp only [ex_law, before, after, Law.ex_const, Law.ex_div_const, div_self pos.ne'] at close
  have error : (2 / 3 * (d * (d + 1) * (2 * d + 1)) / Nat.card R : ℝ) ≤ 1 / 2 := by
    have square : (d : ℝ) ≤ d * d := by exact_mod_cast Nat.le_mul_self d
    have large : (8 * d ^ 3 : ℝ) ≤ Fintype.card R := by exact_mod_cast large
    rw [Nat.card_eq_fintype_card, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    linarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have half : 1 / 2 ≤ ((unif (X → R)).ex fun g => mergedMean μ Φ (g ∘ best)) / mergedMean μ Φ best := by
    linarith [(abs_le.1 close).1]
  exact ((unif (X → R)).exists_ex_le fun g => mergedMean μ Φ (g ∘ best)).imp fun g le => by linarith [(le_div_iff₀ pos).1 half]

/-- **A small range costs only a factor of two.** For a nonnegative function of degree `d`, the positions can be merged into
`8 d³` classes so that half of the mean remains. -/
theorem exists_small_range (degree : DegreeIn (fun c : X → C => c) d Φ) (nonneg : ∀ c, 0 ≤ Φ c)
    (large : 8 * d ^ 3 ≤ Fintype.card R) : ∃ g : X → R, (μ.iid X).ex Φ ≤ 2 * mergedMean μ Φ g := by
  have : Nonempty (X → X) := ⟨id⟩
  obtain ⟨best, le_best⟩ := Finite.exists_max fun e : X → X => mergedMean μ Φ e
  obtain ⟨g, half⟩ := exists_merge_further μ degree nonneg large le_best
  exact ⟨g ∘ best, (le_best id).trans half⟩

end AdviceCollisions
