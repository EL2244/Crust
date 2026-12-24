import Shared.Probability.Basic
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Independence

/-!
# Pairwise independence

Chebyshev's inequality for the number of events that occur gives the birthday paradox, and later the theorem of
Goldreich and Levin.
-/

noncomputable section
namespace MerklePuzzles.Merkle
open Finset

variable {ι α : Type}

/-- Events on two different coordinates of a product are independent. -/
theorem pr_pi_and [Finite ι] (μ : ι → Law α) {i j : ι} (ne : i ≠ j) (E F : α → Prop) :
    ((Law.pi μ).pr fun x => E (x i) ∧ F (x j)) = (μ i).pr E * (μ j).pr F := by
  rw [((Law.mutuallyIndep_pi μ).indep ne).pr_and, Law.pr_pi_apply, Law.pr_pi_apply]

/-- The number of pairwise independent events that occur is rarely far below its mean. -/
theorem pr_count_le [Fintype ι] (μ : Law α) (E : ι → α → Prop) [∀ i a, Decidable (E i a)] {p t : ℝ}
    (each : ∀ i, μ.pr (E i) = p) (pairs : ∀ i j, i ≠ j → (μ.pr fun a => E i a ∧ E j a) = p * p) (ht : 0 < t) :
    (μ.pr fun a => (#{i | E i a} : ℝ) ≤ Fintype.card ι * p - t) ≤ Fintype.card ι * p / t ^ 2 := by
  let X (i : ι) (a : α) : ℝ := if E i a then 1 else 0
  have mean (i : ι) : μ.ex (X i) = p := (μ.pr_eq _).symm.trans (each i)
  have total : (μ.ex fun a => ∑ i, X i a) = Fintype.card ι * p := by simp [Law.ex_sum, mean]
  have uncorrelated (i j : ι) (ne : i ≠ j) : (μ.ex fun a => X i a * X j a) = μ.ex (X i) * μ.ex (X j) := by
    rw [mean, mean, ← pairs i j ne, Law.pr_eq]
    exact μ.ex_congr fun a => by by_cases hi : E i a <;> simp [X, hi]
  have variance : (μ.variance fun a => ∑ i, X i a) ≤ Fintype.card ι * p :=
    calc _ = ∑ i, μ.variance (X i) := μ.variance_sum_of_uncorrelated _ X fun i _ j _ => uncorrelated i j
      _ ≤ ∑ _i : ι, p := sum_le_sum fun i _ =>
        (μ.variance_le_ex (X i) fun a => by by_cases hi : E i a <;> simp [X, hi]).trans (mean i).le
      _ = _ := by simp
  have chebyshev := μ.chebyshev_lower (fun a => ∑ i, X i a) ht
  rw [total] at chebyshev
  refine le_trans (μ.pr_mono fun a h => ?_) (chebyshev.trans (by gcongr))
  simpa only [X, sum_boole] using h

/-! ## The birthday paradox -/

variable (J : Type) [Fintype J] [Nonempty J] {T : ℕ}

/-- Two random lists agree at a given pair of places with probability `1 / X`, where `X` is the number of points. -/
theorem pr_coincidence (p : Fin T × Fin T) :
    ((unif ((Fin T → J) × (Fin T → J))).pr fun x => x.1 p.1 = x.2 p.2) = 1 / Fintype.card J := by
  have one (a : J) : ((unif (Fin T → J)).pr fun x => x p.1 = a) = 1 / Fintype.card J := by
    rw [unif_fun, Law.pr_pi_apply (fun _ => unif J) p.1 (· = a), pr_unif_eq]
  rw [← unif_prod_unif, Law.pr_prod']
  simp only [one, Law.ex_const]

/-- These events are pairwise independent, since in one of the lists two pairs have different places. -/
theorem pr_two_coincidences (p p' : Fin T × Fin T) (ne : p ≠ p') :
    ((unif ((Fin T → J) × (Fin T → J))).pr fun x => x.1 p.1 = x.2 p.2 ∧ x.1 p'.1 = x.2 p'.2) =
      1 / Fintype.card J * (1 / Fintype.card J) := by
  have two {i j : Fin T} (ne : i ≠ j) (a b : J) :
      ((unif (Fin T → J)).pr fun x => x i = a ∧ x j = b) = 1 / Fintype.card J * (1 / Fintype.card J) := by
    rw [unif_fun, pr_pi_and _ ne (· = a) (· = b), pr_unif_eq, pr_unif_eq]
  rw [← unif_prod_unif]
  by_cases same : p.1 = p'.1
  · have ne' : p.2 ≠ p'.2 := fun h => ne (Prod.ext same h)
    rw [Law.pr_prod]
    refine (Law.ex_congr _ fun x => ?_).trans (Law.ex_const _ _)
    exact (Law.pr_congr _ fun _ => and_congr eq_comm eq_comm).trans (two ne' (x p.1) (x p'.1))
  · rw [Law.pr_prod']
    simp only [two same, Law.ex_const]

/-- Two lists of `T` random points out of `X` are disjoint with probability at most `X / T²`. -/
theorem birthday (T : ℕ) [NeZero T] :
    ((unif ((Fin T → J) × (Fin T → J))).pr fun x => ∀ i h, x.1 i ≠ x.2 h) ≤ Fintype.card J / (T * T) := by
  classical
  have hT : (0 : ℝ) < T := Nat.cast_pos.2 (NeZero.pos T)
  have hJ : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have count := pr_count_le (unif ((Fin T → J) × (Fin T → J))) (fun (p : Fin T × Fin T) x => x.1 p.1 = x.2 p.2)
    (t := T * T * (1 / Fintype.card J)) (pr_coincidence J) (pr_two_coincidences J) (by positivity)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sub_self] at count
  refine le_trans (Law.pr_mono _ fun x disjoint => ?_) (count.trans (le_of_eq (by field_simp)))
  simp [disjoint]

end MerklePuzzles.Merkle
