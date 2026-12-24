import TriangleKeys.Appendix.Formula
import TriangleKeys.Appendix.TwoSteps

/-!
# The two distributions, and Proposition A.3

The parameters `p` give a distribution on the components of the square, and the parameters `r` give one on the parts of each
component. The quantities `η'`, `η''` and `ℓ` of the formula are the entropies and the mean sides that the two laser steps
ask for.
-/

noncomputable section
namespace TriangleKeys.Appendix
open Finset Real

/-! ## Distributions of product form -/

section
variable {s : Finset Levels} (nonempty : s.Nonempty) (p : Fin 3 → ℕ → ℝ)

/-- The distribution on `s` that is proportional to `exp (p 0 (e 0) + p 1 (e 1) + p 2 (e 2))`. -/
def gibbs : Law Levels :=
  have pos : 0 < ∑ e ∈ s, exp (∑ j, p j (e j)) := sum_pos (fun _ _ => exp_pos _) nonempty
  .ofFinset s (fun e => exp (∑ j, p j (e j)) / ∑ e ∈ s, exp (∑ j, p j (e j))) (fun _ _ => (div_pos (exp_pos _) pos).le)
    (by rw [← sum_div, div_self pos.ne'])

theorem ex_gibbs (F : Levels → ℝ) :
    (gibbs nonempty p).ex F = ∑ e ∈ s, (exp (∑ j, p j (e j)) / ∑ e ∈ s, exp (∑ j, p j (e j))) * F e := rfl

theorem mass_gibbs (e : Levels) :
    (gibbs nonempty p).mass e = if e ∈ s then exp (∑ j, p j (e j)) / ∑ e ∈ s, exp (∑ j, p j (e j)) else 0 := by
  rw [gibbs, Law.mass_ofFinset]

theorem support_gibbs : (gibbs nonempty p).support = s := by
  have pos : 0 < ∑ e ∈ s, exp (∑ j, p j (e j)) := sum_pos (fun _ _ => exp_pos _) nonempty
  ext e
  simp [Law.mem_support, mass_gibbs, pos.ne']

theorem isGibbs_gibbs {d : ℕ} (le : d ≤ 4) (subset : s ⊆ simplex d) : IsGibbs (gibbs nonempty p) := by
  let total := ∑ e ∈ s, exp (∑ j, p j (e j))
  have pos : 0 < total := sum_pos (fun _ _ => exp_pos _) nonempty
  constructor <;> rw [support_gibbs]
  · exact ⟨d, le, fun e mem => mem_simplex.1 (subset mem)⟩
  refine ⟨fun j u => (p j u - log total / 3) / log 2, fun e mem => ?_⟩
  rw [mass_gibbs, ite_eq_left mem, ← log_div_log, log_div (exp_pos _).ne' pos.ne', log_exp]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  ring

end

theorem least_le_of_eq {x : Fin 3 → ℝ} {y : ℝ} (j : Fin 3) (eq : y = x j) : least x ≤ y := by
  fin_cases j <;> simp [least, eq]

namespace Parameters
variable (P : Parameters) (j : Fin 3)

/-- The distribution `μ` on the fifteen components. -/
def outer : Law Levels := gibbs (simplex_nonempty 4) P.p

/-- The distribution on the parts of a component. -/
def inner (e : Levels) : Law Levels := gibbs (parts_nonempty e) fun j u => if e j = 2 ∧ u = 1 then -P.r j else 0

/-- The two gradings of the square, with their distributions. -/
def splitting : Splitting ((W P.q).pow 2) where
  level := squareLevel
  sublevel := sublevel
  outer := P.outer
  inner := P.inner
  sides := partSides P.q
  gibbs_outer := isGibbs_gibbs _ _ le_rfl subset_rfl
  gibbs_inner e := by
    by_cases zero : HasZero e
    · exact isGibbs_gibbs _ _ (Nat.zero_le 4) (by simp [parts, zero, mem_simplex])
    · exact isGibbs_gibbs _ _ (d := 2) (by norm_num) (by rw [parts, ite_eq_right zero]; exact filter_subset ..)
  covers _ monomial := by simpa only [outer, inner, support_gibbs] using mem_parts monomial
  products e component f part := by
    rw [outer, support_gibbs] at component
    rw [inner, support_gibbs] at part
    exact hasProduct_part P.q_pos component part

/-! ## The first step -/

theorem ex_outer (F : Levels → ℝ) :
    P.outer.ex F = ∑ u ∈ range 5, ∑ v ∈ range (5 - u), P.μ (cyclic j u v (4 - u - v)) * F (cyclic j u v (4 - u - v)) := by
  rw [outer, ex_gibbs, sum_simplex j, sum_simplex 0]
  simp only [μ, weight, Fin.sum_univ_three]

theorem entropy_outer : (P.outer.map (· j)).entropy = ∑ u ∈ range 5, entropyTerm (P.marginal j u) := by
  rw [Law.entropy_map_eq_ex, P.ex_outer j]
  refine sum_congr rfl fun u mem => ?_
  have level : P.outer.pr (· j = u) = P.marginal j u := by
    rw [Law.pr_eq, P.ex_outer j]
    simp [marginal, mem_range.1 mem]
  simp only [cyclic_first, level, ← sum_mul]
  rfl

/-- A mean to which only the components with the level 0 in the direction `j` contribute, and the three that are split. -/
theorem ex_outer_of_vanishes {F : Levels → ℝ} (vanishes : ∀ e, HasZero e → e j ≠ 0 → F e = 0) : P.outer.ex F =
    ∑ v ∈ range 5, P.μ (cyclic j 0 v (4 - v)) * F (cyclic j 0 v (4 - v)) + ∑ k, P.m k * F (cyclic k 2 1 1) := by
  have second (u w : ℕ) (ne : u ≠ 0) : F (cyclic j u 0 w) = 0 := vanishes _ ⟨j + 1, cyclic_second ..⟩ (by simpa)
  have third (u v : ℕ) (ne : u ≠ 0) : F (cyclic j u v 0) = 0 := vanishes _ ⟨j + 2, cyclic_third ..⟩ (by simpa)
  rw [P.ex_outer j, sum_directions j]
  simp [sum_range_succ, second, third, m, cyclic_add_one, cyclic_add_two]
  ring

/-! ## The second step -/

theorem inner_of_hasZero {e : Levels} (zero : HasZero e) : P.inner e = .pure 0 :=
  Law.ext' fun F => by simp [inner, ex_gibbs, parts, zero]

/-- Two parts have the probability `β` each, and the other two have `1 / 2 - β`. -/
theorem ex_inner (F : Levels → ℝ) : (P.inner (cyclic j 2 1 1)).ex F =
    P.β j * (F (cyclic j 0 1 1) + F (cyclic j 2 0 0)) + (1 / 2 - P.β j) * (F (cyclic j 1 0 1) + F (cyclic j 1 1 0)) := by
  rw [inner, ex_gibbs, sum_parts, sum_parts, β]
  simp [sum_directions j]
  field_simp
  ring

theorem entropy_inner : ∀ k, ((P.inner (cyclic j 2 1 1)).map (· k)).entropy =
    cyclic j (2 * entropyTerm (P.β j) + entropyTerm (1 - 2 * P.β j)) 1 1 k := by
  simp only [forall_directions j, Law.entropy_map_eq_ex, Law.pr_eq, ex_inner, cyclic_first, cyclic_second, cyclic_third]
  refine ⟨?_, ?_, ?_⟩ <;> simp [entropyTerm] <;> ring_nf

theorem sides_inner : ∀ k, (P.inner (cyclic j 2 1 1)).ex (partSides P.q (cyclic j 2 1 1) · k) =
    cyclic j (2 * P.β j) (1 - 2 * P.β j) (1 - 2 * P.β j) k * logb 2 P.q := by
  simp only [forall_directions j, partSides, ite_eq_right (not_hasZero j), ex_inner]
  refine ⟨?_, ?_, ?_⟩ <;> simp [componentSides] <;> ring

theorem ex_entropy_inner : (P.outer.ex fun e => ((P.inner e).map (· j)).entropy) =
    P.m j * (2 * entropyTerm (P.β j) + entropyTerm (1 - 2 * P.β j)) + P.m (j + 1) + P.m (j + 2) := by
  have whole (e : Levels) (zero : HasZero e) : ((P.inner e).map (· j)).entropy = 0 := by
    rw [P.inner_of_hasZero zero, Law.map_pure, Law.entropy_pure]
  rw [P.ex_outer_of_vanishes j fun e zero _ => whole e zero,
    sum_eq_zero fun v _ => by rw [whole _ ⟨j, cyclic_first ..⟩, mul_zero]]
  simp only [entropy_inner]
  simp [sum_directions j, cyclic_add_one, cyclic_add_two]

theorem ex_sides : (P.outer.ex fun e => (P.inner e).ex (partSides P.q e · j)) = P.ℓ j := by
  have whole (e : Levels) (zero : HasZero e) :
      (P.inner e).ex (partSides P.q e · j) = if e j = 0 then logb 2 (Λ P.q (e (j + 1))) else 0 := by
    simp only [partSides, ite_eq_left zero, Law.ex_const]
  rw [P.ex_outer_of_vanishes j fun e zero ne => (whole e zero).trans (ite_eq_right ne), ℓ]
  congr 1
  · exact sum_congr rfl fun v _ => by simp [whole (cyclic j 0 v (4 - v)) ⟨j, cyclic_first ..⟩]
  · simp only [sides_inner]
    simp only [sum_directions j, cyclic_add_one, cyclic_add_two, cyclic_first]
    ring

/-! ## The proposition -/

theorem μ_pos (e : Levels) : 0 < P.μ e := by
  rw [μ, ← sum_simplex 0 4]
  exact div_pos (exp_pos _) (sum_pos (fun _ _ => exp_pos _) (simplex_nonempty 4))

theorem ℓ_pos : 0 < P.ℓ j := by
  have split (k : Fin 3) : 0 ≤ (1 - 2 * P.β k) * P.m k := by
    refine mul_nonneg ?_ (P.μ_pos _).le
    rw [sub_nonneg, β, mul_one_div, div_le_one (by positivity)]
    linarith [exp_pos (-P.r k)]
  have own : 0 ≤ 2 * P.β j * P.m j := mul_nonneg (by rw [β]; positivity) (P.μ_pos _).le
  have long : 1 < Λ P.q 1 := by simpa [Λ] using Nat.mul_lt_mul_of_lt_of_le one_lt_two P.q_pos P.q_pos
  exact add_pos_of_pos_of_nonneg
    (sum_pos' (fun _ _ => mul_nonneg (P.μ_pos _).le (logb_two_natCast_nonneg _))
      ⟨1, by simp, mul_pos (P.μ_pos _) (logb_pos one_lt_two (Nat.one_lt_cast.2 long))⟩)
    (mul_nonneg (add_nonneg (add_nonneg own (split _)) (split _)) (logb_two_natCast_nonneg _))

/-- **Proposition A.3,** for every `q ≥ 1` and every choice of the eighteen parameters. -/
theorem bilinearExponent_le_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    bilinearExponent a b c ≤ P.bound a b c := by
  let g := least fun j => P.ℓ j / ![a, b, c] j
  have shape : ∀ j, 0 < ![a, b, c] j := (forall_directions 0).2 ⟨ha, hb, hc⟩
  have pos : 0 < g := lt_min (div_pos (P.ℓ_pos 0) ha) (lt_min (div_pos (P.ℓ_pos 1) hb) (div_pos (P.ℓ_pos 2) hc))
  have firstStep (j : Fin 3) : P.η' ≤ (P.outer.map (· j)).entropy := least_le_of_eq j (P.entropy_outer j)
  have secondStep (j : Fin 3) : P.η'' ≤ P.outer.ex fun e => ((P.inner e).map (· j)).entropy :=
    least_le_of_eq j (P.ex_entropy_inner j)
  have long (j : Fin 3) : ![a, b, c] j * g ≤ P.ℓ j := (le_div_iff₀' (shape j)).1 (least_le_of_eq j rfl)
  have inequality : P.η' + P.η'' + bilinearExponent a b c * g ≤ logb 2 ((P.q + 2) ^ 2 : ℕ) :=
    P.splitting.le_logb_borderRank (shape := ![a, b, c]) firstStep secondStep ((hasBorderRank_W P.q).pow 2) (by positivity)
      shape fun j => (long j).trans (P.ex_sides j).ge
  rw [Nat.cast_pow, logb_pow] at inequality
  push_cast at inequality
  exact (le_div_iff₀ pos).2 (by linarith)

end TriangleKeys.Appendix.Parameters
