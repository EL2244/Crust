import Mathlib
import Shared.Probability.Basic

/-!
# Sampling at pairwise independent points

A random affine subspace is described by a few vectors, and its many points are pairwise independent. By Chebyshev's
inequality they are enough to estimate the probability of any event.
-/

noncomputable section
namespace Cryptography
open Finset

section Chebyshev
variable {Ω A ι : Type} [Finite Ω] [Nonempty Ω] [Fintype ι] {μ : Law A} {q : ι → Ω → A}

/-- The variance of the number of pairwise independent samples that lie in an event. -/
theorem ex_count_sub_sq_le (pairs : ∀ i j, i ≠ j → (law fun ω => (q i ω, q j ω)) = μ.prod μ)
    (each : ∀ i, law (q i) = μ) (E : A → Prop) [DecidablePred E] :
    ((unif Ω).ex fun ω => ((#{i | E (q i ω)} : ℝ) - Fintype.card ι * μ.pr E) ^ 2) ≤ Fintype.card ι / 4 := by
  classical
  let d (a : A) : ℝ := (if E a then 1 else 0) - μ.pr E
  have mean : μ.ex d = 0 := by rw [Law.ex_sub, ← Law.pr_eq, Law.ex_const, sub_self]
  have square : (μ.ex fun a => d a * d a) ≤ 1 / 4 := by
    have point (a : A) : d a * d a = if E a then (1 - μ.pr E) ^ 2 else μ.pr E ^ 2 := by
      simp only [d]
      split_ifs <;> ring
    rw [μ.ex_congr point, Law.ex_ite]
    nlinarith [sq_nonneg (μ.pr E - 1 / 2)]
  have term (i j : ι) : ((unif Ω).ex fun ω => d (q i ω) * d (q j ω)) ≤ if i = j then 1 / 4 else 0 := by
    split_ifs with h
    · subst h
      exact (congrArg (·.ex fun a => d a * d a) (each i)).trans_le square
    · refine le_of_eq ((congrArg (·.ex fun w => d w.1 * d w.2) (pairs i j h)).trans ?_)
      rw [Law.ex_prod_mul, mean, mul_zero]
  have expand (ω : Ω) : ((#{i | E (q i ω)} : ℝ) - Fintype.card ι * μ.pr E) ^ 2 = ∑ i, ∑ j, d (q i ω) * d (q j ω) := by
    rw [← sum_mul_sum, ← sq]
    simp [d]
  simp only [expand, Law.ex_sum]
  exact (sum_le_sum fun i _ => sum_le_sum fun j _ => term i j).trans_eq (by simp [div_eq_mul_inv])

/-- Chebyshev's inequality for the number of pairwise independent samples that lie in an event. -/
theorem pr_count_far_le [Nonempty ι] (pairs : ∀ i j, i ≠ j → (law fun ω => (q i ω, q j ω)) = μ.prod μ)
    (each : ∀ i, law (q i) = μ) (E : A → Prop) [DecidablePred E] {δ : ℝ} (hδ : 0 < δ) :
    ((unif Ω).pr fun ω => Fintype.card ι * δ ≤ |(#{i | E (q i ω)} : ℝ) - Fintype.card ι * μ.pr E|) ≤
      1 / (4 * δ ^ 2 * Fintype.card ι) := by
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  calc _ ≤ (unif Ω).pr fun ω => (Fintype.card ι * δ) ^ 2 ≤ ((#{i | E (q i ω)} : ℝ) - Fintype.card ι * μ.pr E) ^ 2 :=
        Law.pr_mono _ fun ω h => (pow_le_pow_left₀ (by positivity) h 2).trans_eq (sq_abs _)
    _ ≤ Fintype.card ι / 4 / (Fintype.card ι * δ) ^ 2 :=
        (Law.pr_ge_le _ (fun _ => sq_nonneg _) (by positivity)).trans
          (div_le_div_of_nonneg_right (ex_count_sub_sq_le pairs each E) (by positivity))
    _ = _ := by field_simp

end Chebyshev

section Points
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {ν : ℕ}

/-- The point with coordinates `c` in the affine subspace with origin `ω.1` and directions `ω.2`. -/
def affinePoint (c : Fin ν → K) (ω : V × (Fin ν → V)) : V := ω.1 + ∑ l, c l • ω.2 l

theorem affinePoint_add (c : Fin ν → K) (ω ω' : V × (Fin ν → V)) :
    affinePoint c (ω + ω') = affinePoint c ω + affinePoint c ω' := by
  simp only [affinePoint, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, sum_add_distrib]
  abel

variable [Finite V]

theorem law_affinePoint (c : Fin ν → K) : law (affinePoint (V := V) c) = unif V :=
  law_of_surjective (.mk' (affinePoint c) (affinePoint_add c)) fun v => ⟨(v, 0), by simp [affinePoint]⟩

theorem law_affinePoint_pair (c c' : Fin ν → K) (ne : c ≠ c') :
    (law fun ω : V × (Fin ν → V) => (affinePoint c ω, affinePoint c' ω)) = (unif V).prod (unif V) := by
  rw [unif_prod_unif]
  refine law_of_surjective (.mk' (fun ω => (affinePoint c ω, affinePoint c' ω)) (by simp [affinePoint_add])) ?_
  rintro ⟨v, v'⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  let u := (c' l - c l)⁻¹ • (v' - v)
  have hu : c' l • u - c l • u = v' - v := by
    rw [← sub_smul, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 hl.symm), one_smul]
  refine ⟨(v - c l • u, fun j => if j = l then u else 0), ?_⟩
  have second : v - c l • u + c' l • u = v' := by rw [sub_add_eq_add_sub, add_sub_assoc, hu, add_sub_cancel]
  simp [affinePoint, second]

end Points

/-- The inner products of `x` with all the points follow from those with the origin and the directions. -/
theorem affinePoint_dotProduct {K ι : Type} [Field K] [Fintype ι] {ν : ℕ} (c : Fin ν → K)
    (ω : (ι → K) × (Fin ν → ι → K)) (x : ι → K) :
    affinePoint c ω ⬝ᵥ x = affinePoint c (ω.1 ⬝ᵥ x, fun l => ω.2 l ⬝ᵥ x) := by
  simp only [affinePoint, add_dotProduct, sum_dotProduct, smul_dotProduct]

end Cryptography
