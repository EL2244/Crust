import SearchToDecision.RareSets.Mass
import SearchToDecision.Analysis.NoiseSpectrum

/-!
# Densities that reach a set

The doubling argument follows a density through several stages. In each it keeps a constant share of the mass and then smooths
it, until a constant share lands in the set where uniformity fails. This file names that outcome, and draws from it the two
conclusions of Lemmas 11.3 and 11.4. The second has a constant that does not depend on the number of stages.
-/

noncomputable section
namespace SearchToDecision
open Fintype (card)
namespace RareSets

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι]

/-- The density `a` reaches the set `Bad` within `R` stages, each of at least `m₀` steps. -/
def Reaches (Bad : Matrix ρ ι F → Prop) (m₀ : ℕ) : ℕ → (Matrix ρ ι F → ℝ) → Prop
  | 0, _ => False
  | R + 1, a => ∃ ν : Matrix ρ ι F → ℝ, (∀ x, 0 ≤ ν x) ∧ (∀ x, ν x ≤ a x) ∧ 𝔼 x, a x ≤ 2 ^ 14 * (𝔼 x, ν x) ∧
      ((∃ j, (𝔼 x, ν x) / 2 ^ 40 < massOn (T j ν) Bad) ∨ ∃ m ≥ m₀, Reaches Bad m₀ R (T m ν))

variable {Bad Bad' : Matrix ρ ι F → Prop} {m₀ R : ℕ} {a ν : Matrix ρ ι F → ℝ}

/-- **Conclusion (i).** After some number of steps, a noticeable share of the mass lies in the set. -/
theorem Reaches.exists_mass (reaches : Reaches Bad m₀ R a) : ∃ j, 𝔼 x, a x ≤ 2 ^ 40 * (2 ^ 14) ^ R * massOn (T j a) Bad := by
  induction R generalizing a with
  | zero => exact reaches.elim
  | succ R ih =>
    obtain ⟨ν, nonneg, le, share, next⟩ := reaches
    obtain ⟨j, hit⟩ : ∃ j, 𝔼 x, ν x ≤ 2 ^ 40 * (2 ^ 14) ^ R * massOn (T j ν) Bad := by
      rcases next with ⟨j, hit⟩ | ⟨m, -, later⟩
      · have := massOn_nonneg (T_nonneg j nonneg) Bad
        exact ⟨j, by grw [← one_le_pow₀ (n := R) (by norm_num)]; linarith⟩
      · obtain ⟨j, hit⟩ := ih later
        exact ⟨j + m, by rwa [T_add, ← mean_T m ν]⟩
    use j
    calc 𝔼 x, a x ≤ 2 ^ 14 * (2 ^ 40 * (2 ^ 14) ^ R * massOn (T j a) Bad) := by grw [share, hit, massOn_mono (T_mono j le)]
      _ = _ := by ring

/-- Each step at least halves the variance. -/
theorem variance_T_le_halves (m : ℕ) (f : Matrix ρ ι F → ℝ) : Var (T m f) ≤ Var f / 2 ^ m := by
  have two_le : (2 : ℝ) ≤ card F := mod_cast Fintype.one_lt_card
  grw [variance_T_le_div, ← two_le]
  gcongr <;> grind

variable [DecidableEq ι] {A : Finset ι}

/-- The mass on a symmetric set is bounded through the second moment of the symmetrized density. -/
theorem sq_massOn_le (symmetric : Marked (fun x => ind (Bad x)) A) (j : ℕ) (ν : Matrix ρ ι F → ℝ) :
    massOn (T j ν) Bad ^ 2 ≤ (𝔼 x, sym A ν x ^ 2) * ℙ[x, Bad x] := by
  have symmetrize : massOn (T j ν) Bad = 𝔼 x, T j (sym A ν) x * ind (Bad x) := by
    rw [massOn, ← mean_sym A, T_sym]
    refine Law.ex_congr _ fun x => .trans (Law.ex_congr _ fun g => ?_) (Law.ex_mul_const ..)
    exact congrArg _ (symmetric g.1 g.2 x)
  have contracts : 𝔼 x, T j (sym A ν) x ^ 2 ≤ 𝔼 x, sym A ν x ^ 2 := (Law.ex_mono _ (sq_T_le j _)).trans_eq (mean_T ..)
  grw [symmetrize, Law.ex_mul_sq_le, ← contracts]
  simp only [sq (ind _), ← ind_and, and_self, ← pr_eq_ex_ind, le_refl]

/-- **Conclusion (ii).** If the symmetrized density is spread out, every symmetric set that contains a set it reaches has constant
measure. Keeping a share of the mass makes the density less spread out by a constant factor, and 64 steps undo that. -/
theorem Reaches.pr_gt (reaches : Reaches Bad 64 R a) (contains : ∀ x, Bad x → Bad' x)
    (symmetric : Marked (fun x => ind (Bad' x)) A) (spread : 𝔼 x, sym A a x ^ 2 ≤ 64 * (𝔼 x, a x) ^ 2) :
    1 / 2 ^ 114 < ℙ[x, Bad' x] := by
  induction R generalizing a with
  | zero => exact reaches.elim
  | succ R ih =>
    obtain ⟨ν, nonneg, le, share, next⟩ := reaches
    have mean_nonneg : 0 ≤ 𝔼 x, ν x := Law.ex_nonneg _ _ nonneg
    have less_spread : 𝔼 x, sym A ν x ^ 2 ≤ 2 ^ 34 * (𝔼 x, ν x) ^ 2 :=
      calc _ ≤ 𝔼 x, sym A a x ^ 2 := Law.ex_mono _ fun x =>
            pow_le_pow_left₀ (Law.ex_nonneg _ _ fun _ => nonneg _) (Law.ex_mono _ fun _ => le _) 2
        _ ≤ _ := by linarith [pow_le_pow_left₀ (mean_nonneg.trans (Law.ex_mono _ le)) share 2]
    rcases next with ⟨j, hit⟩ | ⟨m, hm, later⟩
    · have more : massOn (T j ν) Bad ≤ massOn (T j ν) Bad' := Law.ex_mono _ fun x => by grw [ind_mono (contains x)]
      refine lt_of_mul_lt_mul_left (a := 2 ^ 34 * (𝔼 x, ν x) ^ 2) ?_ (by positivity)
      calc _ = ((𝔼 x, ν x) / 2 ^ 40) ^ 2 := by ring
        _ < massOn (T j ν) Bad' ^ 2 := by gcongr; exact hit.trans_le more
        _ ≤ _ := by grw [sq_massOn_le symmetric j ν, less_spread]
    · refine ih later ?_
      have mixed : Var (T m (sym A ν)) ≤ Var (sym A ν) / 2 ^ 64 := by grw [variance_T_le_halves, hm]; norm_num
      rw [Law.variance_eq _ (T m _), mean_T, mean_sym, T_sym] at mixed
      rw [mean_T]
      linarith [Law.variance_le_ex_sq (unif _) (sym A ν), sq_nonneg (𝔼 x, ν x)]

end RareSets

end SearchToDecision
