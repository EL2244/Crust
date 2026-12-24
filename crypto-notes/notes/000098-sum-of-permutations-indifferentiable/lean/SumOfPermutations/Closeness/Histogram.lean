import SumOfPermutations.Real.Step

/-!
# The expected histogram is a martingale with small steps (Section 11.1)

The distinguisher can rig the table, but not the histogram of `F`, which was fixed before its first query. A query changes
what it expects of that histogram by little more than one input.
-/

noncomputable section
namespace SumOfPermutations.View
open Finset
open scoped BigOperators
variable {Γ : Graph} (s : View Γ)

/-- The relative deviation of the expected histogram of `F` from a flat one. -/
def D (z : Γ.Z) : ℝ := Γ.d / Γ.L * ∑ x, s.colorProb x z - 1

def Λ : ℝ := (Γ.matrix s.D).opNorm

theorem expect_D : 𝔼 z, s.D z = 0 := by
  have one (x : Γ.X) : ∑ z, s.colorProb x z = 1 := (s.posterior.map (·.color x)).sum_mass
  simp only [D, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  rw [div_mul_eq_mul_div, ← Γ.sum_Z, sum_comm, sub_eq_zero, div_eq_one_iff_eq Γ.L_pos.ne']
  simp [one, Graph.L]

variable {s} {P : Params Γ} {π : Matching Γ}

theorem matrix_D_empty (P : Params Γ) : Γ.matrix (empty : View Γ).D = 0 := by
  have flat (z : Γ.Z) : (empty : View Γ).D z = 0 := by
    rw [D, valid_empty.sum_colorProb, valid_empty.card_fresh, w_empty P, show (empty : View Γ).count z = 0 from rfl,
      show (empty : View Γ).size = 0 from rfl]
    field_simp [Γ.L_pos.ne', Γ.d_pos.ne']
    simp
  ext u v
  simp [Graph.matrix, flat]

theorem Valid.ex_D_after (hs : s.Valid) (c : Query Γ) (z : Γ.Z) : (s.posterior.ex fun π => (s.after π c).D z) = s.D z := by
  simp only [D, Law.ex_sub, Law.ex_const_mul, Law.ex_const, Law.ex_sum, colorProb, Law.pr_eq]
  simp only [fun x => hs.ex_after c fun _ π => if π.color x = z then 1 else 0]

theorem Valid.ex_matrix_D_after (hs : s.Valid) (c : Query Γ) (u v : Γ.V) :
    (s.posterior.ex fun π => Γ.matrix (s.after π c).D u v) = Γ.matrix s.D u v :=
  (ex_expect _ _).trans (expect_congr rfl fun z _ => by split_ifs <;> simp [hs.ex_D_after])

/-- The bound on the increments in the proof of Lemma 11.1. -/
theorem Valid.opNorm_step_le (hs : s.Valid) (room : s.size + 1 < P.q) (fits : s.Fits π) (c : Query Γ) :
    (Γ.matrix (s.after π c).D - Γ.matrix s.D).opNorm ≤ 1.1 / Γ.L := by
  have early : s.Early P := ⟨hs, by omega⟩
  have hL := Γ.L_pos
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = if π.subject c ∈ s.fresh then 1 else 0 := ⟨_, rfl⟩
  have range : 0 ≤ I ∧ I ≤ 1 := by split_ifs at hI <;> simp [hI]
  have fewer : (s.fresh.card : ℝ) = (s.after π c).fresh.card + I := by
    rw [fresh_after, hI]
    split_ifs with new
    · exact_mod_cast (card_erase_add_one new).symm
    · simp [new]
  -- (11.2)
  have step (z : Γ.Z) : Γ.L * ((s.after π c).D z - s.D z) =
      I * (Γ.d * (if π.color (π.subject c) = z then 1 else 0) - 1 - (Γ.d * s.w z - 1)) +
        (s.after π c).fresh.card * (Γ.d * ((s.after π c).w z - s.w z)) := by
    have count : ((s.after π c).count z : ℝ) = s.count z + I * if π.color (π.subject c) = z then 1 else 0 := by
      rw [hs.count_after fits, hI]
      by_cases new : π.subject c ∈ s.fresh <;> simp [new]
    rw [D, D, hs.sum_colorProb, (hs.after fits c).sum_colorProb, count, fewer]
    field_simp
    ring
  rw [← Γ.matrix_sub, le_div_iff₀' hL, ← Γ.opNorm_const_mul _ hL.le]
  simp only [step]
  refine (Γ.opNorm_add_le _ _).trans ?_
  rw [Γ.opNorm_const_mul _ range.1, Γ.opNorm_const_mul _ (Nat.cast_nonneg _)]
  have seen := (Γ.opNorm_sub_le _ _).trans (add_le_add (Γ.opNorm_point_le (π.color (π.subject c)))
    ((Γ.opNorm_le_expect_abs _).trans (expect_le univ_nonempty fun z _ => early.w_near z)))
  have unseen := mul_le_mul (show ((s.after π c).fresh.card : ℝ) ≤ Γ.L from Nat.cast_le.2 (card_le_univ _))
    ((Γ.opNorm_le_expect_abs _).trans (hs.expect_w_step_le room fits c)) (Matrix.opNorm_nonneg _) hL.le
  rw [mul_div_cancel₀ _ hL.ne'] at unseen
  have tiny : 1 / Γ.d ≤ 0.001 := (div_le_iff₀ Γ.d_pos).2 (by linarith [Γ.L_le_d, Γ.L_ge P.n_ge])
  linarith [(mul_le_of_le_one_left (Matrix.opNorm_nonneg _) range.2).trans seen, P.σ_le]

end SumOfPermutations.View
