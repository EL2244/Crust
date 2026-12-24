import SearchToDecision.Codes.Monomial

/-!
# Guessing the secret on a few columns

There are at most `qN` choices of an image and a scalar for each column. So a random monomial map undoes the secret on a set `B`
of columns with probability at least `(qN)^(-|B|)`.
-/

noncomputable section
namespace SearchToDecision
open MonomialMap
open Fintype (card)

/-- Markov's inequality, read as a lower bound on the mean. -/
theorem pr_mul_le_ex_of_le {Ω : Type} (μ : Law Ω) {E : Ω → Prop} {φ : Ω → ℝ} {c : ℝ} (nonneg : ∀ ω, 0 ≤ φ ω)
    (large : ∀ ω, E ω → c ≤ φ ω) : μ.pr E * c ≤ μ.ex φ := by
  classical
  rw [Law.pr_eq, ← Law.ex_mul_const]
  exact μ.ex_mono fun ω => by by_cases holds : E ω <;> simp [holds, large, nonneg]

variable {F ι : Type} [Field F] [Fintype F] [Fintype ι] [Nonempty ι]

theorem le_pr_mem_fixing (B : Finset ι) : 1 / (card F * card ι : ℝ) ^ B.card ≤ ℙ[g : MonomialMap F ι, g ∈ fixing F B] := by
  classical
  let guess (g : MonomialMap F ι) (j : B) : F × ι := (g.scalar j, g.perm j)
  have each (v : B → F × ι) : ℙ[g, guess g = v] ≤ ℙ[g : MonomialMap F ι, g ∈ fixing F B] := by
    by_cases possible : ∃ g, guess g = v
    · obtain ⟨g, rfl⟩ := possible
      refine le_trans (Law.pr_mono _ fun h same => inv_mul_mem_fixing fun j hj => ?_)
        (pr_unif_comp (law_mul_left g⁻¹) (· ∈ fixing F B)).le
      exact ⟨congrArg (fun v => (v ⟨j, hj⟩).2) same, Units.ext (congrArg (fun v => (v ⟨j, hj⟩).1) same)⟩
    · exact (Law.pr_eq_zero _ (not_exists.1 possible)).trans_le (Law.pr_nonneg _ _)
  have total := Law.pr_exists_le_card_mul_const _ each
  rw [Law.pr_eq_one _ fun g => ⟨guess g, rfl⟩, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Nat.cast_pow,
    Nat.cast_mul] at total
  exact (div_le_iff₀' (by positivity)).2 total

/-- If `φ` is at least `c` at the maps that agree with `g` on `B`, then its mean is at least `c` times the chance of a right
guess. -/
theorem le_mean_of_guess (B : Finset ι) (g : MonomialMap F ι) {φ : MonomialMap F ι → ℝ} {c : ℝ} (c_nonneg : 0 ≤ c)
    (nonneg : ∀ h, 0 ≤ φ h) (right : ∀ h ∈ fixing F B, c ≤ φ (g * h)) : c / (card F * card ι : ℝ) ^ B.card ≤ 𝔼 h, φ h :=
  calc c / (card F * card ι : ℝ) ^ B.card
      = 1 / (card F * card ι : ℝ) ^ B.card * c := by ring
    _ ≤ ℙ[h : MonomialMap F ι, h ∈ fixing F B] * c := by grw [le_pr_mem_fixing B]
    _ ≤ 𝔼 h : MonomialMap F ι, φ (g * h) := pr_mul_le_ex_of_le _ (fun _ => nonneg _) right
    _ = 𝔼 h, φ h := mean_mul_left g φ

end SearchToDecision
