import FunctionInversion.Intersections
import FunctionInversion.Verifier.Close
import FunctionInversion.Verifier.Overlap

/-!
# Most rounds are good

Lemma 8.3. On a uniform extension, a segment with small overlap is good (Lemma 7.4). The round's segment looks the same
on the real function (Lemma 8.1), and its overlap is small (Lemma 8.2).
-/

noncomputable section
namespace FunctionInversion
open Finset

variable [Parameters] [Setting] {m : ℕ}

/-- The transcript of `e a` has a small overlap, and yet a large `γ`. -/
def Exceptional (e : Fin (m + 1) → Location) (a : Fin (m + 1)) (ρ : Assignment U Y) (g : U → Y) : Prop :=
  overlap ρ e a g ≤ β ∧ 1 / (P : ℝ) ^ 74 < γ ρ (e a) g

theorem exceptional_determined (e : Fin (m + 1) → Location) (a : Fin (m + 1)) (ρ : Assignment U Y) :
    DeterminedBy (σ ρ (e a)) (Exceptional e a ρ) := fun f g agree => by
  simp only [Exceptional, overlap, γ, (σ_adaptive ρ (e a)).given_determined _ f g agree,
    offshoot_determined ρ _ f g agree]

theorem overlap_comp_perm (ρ : Assignment U Y) (e : Fin (m + 1) → Location) (π : Equiv.Perm (Fin (m + 1)))
    (a : Fin (m + 1)) (f : U → Y) : overlap ρ (e ∘ π) a f = overlap ρ e (π a) f := by
  simp only [overlap, sum_erase_eq_sub (mem_univ _), Function.comp_apply,
    fun g => Equiv.sum_comp π fun b => (#(σ ρ (e (π a)) g ∩ σ ρ (e b) g) : ℝ)]

/-- By symmetry, Lemma 7.4 applies to the round's own segment. -/
theorem rarely_exceptional_on_extension (many : m₀ ≤ m) (Z : List Round) (f : U → Y) :
    𝐄 e : Fin (m + 1) → Location, given (known Z e) (fun g => 𝟙[Exceptional e 0 (revealed Z e g) g]) f ≤
      1 / (P : ℝ) ^ 7 := by
  have extension (e : Fin (m + 1) → Location) (g : U → Y) :
      Exceptional e 0 (revealed Z e f) ((known Z e f).piecewise f g) = Exceptional e 0 (revealed Z e f) g :=
    exceptional_determined e 0 _ g _ fun x hx => piecewise_eq_of_notMem _ _ _ <| by
      rw [(revealed_fixesHistory Z e f 0).σ_eq, domain_revealed] at hx
      exact (mem_sdiff.1 hx).2
  simp only [given, (revealed_determined Z _).on_piecewise (Subset.refl _), extension, ex_ind]
  rw [ex_own_location_eq (fun e a => Pr[g : U → Y | Exceptional e a (revealed Z e f) g]) fun e π a => by
    simp only [Exceptional, revealed_comp_perm, overlap_comp_perm, Function.comp_apply]]
  exact Law.ex_le_const _ fun e => small_overlap_small_γ _ many e

/-- The three ways in which a round can fail to be good. -/
theorem pr_not_good_le (many : m₀ ≤ m) (μ : Law ((U → Y) × List Round)) :
    𝐄 w ∼ μ, Pr[e : Fin (m + 1) → Location | ¬Good w.2 e w.1] ≤
      1 / (P : ℝ) ^ 7 + (1 / (P : ℝ) ^ 7 + 𝐄 e : Fin (m + 1) → Location, segmentBias μ e) := by
  let E (e : Fin (m + 1) → Location) (w : (U → Y) × List Round) := Exceptional e 0 (revealed w.2 e w.1) w.1
  have transfer (e : Fin (m + 1) → Location) : μ.pr (E e) ≤ (forget (known · e) μ).pr (E e) + segmentBias μ e := by
    rw [← pr_forget_of_determined (S := (knownWithSegment · e)) (E := E e) (μ := μ) fun Z =>
      determined_after_segment Z e (exceptional_determined e 0)]
    exact (close_statDist _ _).pr_le _
  calc 𝐄 w ∼ μ, Pr[e : Fin (m + 1) → Location | ¬Good w.2 e w.1]
      ≤ 𝐄 w ∼ μ, (1 / (P : ℝ) ^ 7 + 𝐄 e : Fin (m + 1) → Location, 𝟙[E e w]) := μ.ex_mono fun w =>
        (Law.pr_le_add _ (G := (E · w)) fun e bad => (lt_or_ge β _).imp_right (⟨·, not_le.1 bad⟩)).trans
          (add_le_add (overlap_small w.2 w.1 many) le_rfl)
    _ ≤ 1 / (P : ℝ) ^ 7 + 𝐄 e : Fin (m + 1) → Location, ((forget (known · e) μ).pr (E e) + segmentBias μ e) := by
        rw [Law.ex_add, Law.ex_const, Law.ex_comm]
        exact add_le_add le_rfl (Law.ex_mono _ transfer)
    _ ≤ _ := by
        simp only [Law.ex_add, forget, Law.pr_bind]
        rw [Law.ex_comm]
        gcongr
        exact μ.ex_le_const fun w => rarely_exceptional_on_extension many w.2 w.1

/-- **Lemma 8.3.** If the earlier rounds say little about the function, then the next round is good with probability at
least `1 - 3 / P ^ 7`. -/
theorem most_rounds_good {μ : Law ((U → Y) × List Round)} {ν : Law (List Round)}
    (close : KLAtMost μ ((unif (U → Y)).prod ν) ((P : ℝ) ^ 8 * m₀)) :
    𝐄 j : Fin m₀, 𝐄 w ∼ μ, Pr[e : Fin (m₀ + j + 1) → Location | ¬Good w.2 e w.1] ≤ 3 / (P : ℝ) ^ 7 := by
  refine (Law.ex_mono _ fun j : Fin m₀ => pr_not_good_le (Nat.le_add_right m₀ j) μ).trans ?_
  simp only [Law.ex_add, Law.ex_const]
  linear_combination segment_looks_uniform close

end FunctionInversion
