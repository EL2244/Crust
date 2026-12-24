import Shared.LinearAlgebra.Jensen
import Shared.Probability.Basic

/-!
# Making the terms independent

A sum `∑ v, X v (S v)` along a uniform permutation `S` has dependent terms. We compare it with the same sum along a
uniform function `F`, whose terms are independent.

Write `F = S ∘ π`, where `π` is independent of `S` and sends each point to a representative of its fibre. Most points
represent themselves, and by symmetry the others go to a uniform place, where a centered term contributes nearly nothing.
So given `S`, the mean of the sum along `F` is a multiple of the sum along `S`, and Jensen's inequality applies.
-/

noncomputable section
namespace SecretSBoxes.LowDegree
open Finset Equiv

variable {W : Type} [Fintype W]

/-- Some permutation sends each value of `G` to one of its preimages. -/
theorem exists_preimages (G : W → W) : ∃ σ : Perm W, ∀ a, (∃ v, G v = a) → G (σ a) = a := by
  classical
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair (fun a : {a // ∃ v, G v = a} => a.1) (fun a => a.2.choose)
    Subtype.val_injective fun a b h => Subtype.ext (a.2.choose_spec.symm.trans ((congrArg G h).trans b.2.choose_spec))
  exact ⟨σ, fun a h => (congrArg G (hσ ⟨a, h⟩)).trans h.choose_spec⟩

/-- A choice of such a permutation. -/
def preimages (G : W → W) : Perm W := (exists_preimages G).choose

variable [Nonempty W]

variable (W) in
/-- The random map `π`. It sends each point to the representative of its fibre under a uniform function `G`. The points
are then renamed by a uniform `τ`, so that all of them are treated alike. -/
def representatives : Law (W → W) :=
  (unif (Perm W)).bind fun τ => law fun (G : W → W) v => τ (preimages G (G (τ.symm v)))

/-- `S ∘ π` is a uniform function. -/
theorem ex_comp_representatives (φ : (W → W) → ℝ) :
    ((unif (Perm W)).ex fun S => (representatives W).ex fun π => φ fun v => S (π v)) = (unif (W → W)).ex φ := by
  rw [Law.ex_comm, representatives, Law.ex_bind]
  refine (Law.ex_congr _ fun τ => ?_).trans (Law.ex_const _ _)
  calc _ = (unif (W → W)).ex fun G => (unif (Perm W)).ex fun S => φ fun v => S (G (τ.symm v)) :=
        Law.ex_congr (unif (W → W)) fun G =>
          ex_unif_comp (law_mul_right (τ * preimages G)) fun S : Perm W => φ fun v => S (G (τ.symm v))
    _ = _ := by
        rw [Law.ex_comm]
        exact (Law.ex_congr _ fun S : Perm W => ex_unif_equiv (arrowCongr τ S) φ).trans (Law.ex_const _ _)

/-- The probability that `π` sends `v` to `u`. -/
def sendsTo (v u : W) : ℝ := (representatives W).pr fun π => π v = u

theorem sendsTo_rename (κ : Perm W) (v u : W) : sendsTo (κ v) (κ u) = sendsTo v u := by
  simp only [sendsTo, representatives, Law.pr_bind, pr_law]
  rw [← ex_unif_comp (law_mul_left κ)]
  simp [Perm.mul_def]

/-- There are as many representatives as `G` has values, and a uniform function misses a point with probability at most
`1 / e ≤ 3 / 8`. -/
theorem le_sum_sendsTo_self : Fintype.card W * (5 / 8 : ℝ) ≤ ∑ v : W, sendsTo v v := by
  classical
  have missed (a : W) : ((unif (W → W)).pr fun G => ∀ v, ¬G v = a) ≤ 3 / 8 := by
    rw [pr_unif_forall (¬· = a), Law.pr_not, pr_unif_eq]
    refine (Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast Fintype.card_pos)).trans ?_
    exact Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  simp only [sendsTo, representatives, Law.pr_bind, pr_law, ← Law.ex_sum]
  refine Law.const_le_ex _ fun τ => ?_
  calc Fintype.card W * (5 / 8 : ℝ) = ∑ _a : W, (5 / 8 : ℝ) := by simp
    _ ≤ ∑ a : W, (unif (W → W)).pr fun G => ¬∀ v, ¬G v = a :=
        sum_le_sum fun a _ => by rw [Law.pr_not]; linarith [missed a]
    _ ≤ _ := by
        simp only [Law.pr_eq, ← Law.ex_sum]
        refine Law.ex_mono _ fun G => le_of_le_of_eq (sum_le_sum fun a _ => ?_) (Equiv.sum_comp (τ * preimages G) _)
        by_cases value : ∃ v, G v = a
        · have fixed : G (preimages G a) = a := (exists_preimages G).choose_spec a value
          simp [value, fixed]
        · rw [ite_eq_right (by simpa using value)]
          split_ifs <;> norm_num

/-- `π` keeps a point in place with probability `q ≥ 1 / 2`, and otherwise sends it to a uniform place. -/
theorem sendsTo_eq [DecidableEq W] (four : 4 ≤ Fintype.card W) :
    ∃ q ≥ (1 / 2 : ℝ), ∃ p, ∀ v u : W, sendsTo v u = p + if u = v then q else 0 := by
  obtain ⟨o⟩ := ‹Nonempty W›
  have four : (4 : ℝ) ≤ Fintype.card W := by exact_mod_cast four
  have stay (v : W) : sendsTo v v = sendsTo o o := by simpa using sendsTo_rename (swap o v) o o
  have move {v u : W} (ne : u ≠ v) : sendsTo v u = (1 - sendsTo o o) / (Fintype.card W - 1) := by
    have alike (x : W) : sendsTo v x = sendsTo v u + if x = v then sendsTo o o - sendsTo v u else 0 := by
      split_ifs with h
      · rw [h, stay, add_sub_cancel]
      · simpa [swap_apply_of_ne_of_ne ne.symm (Ne.symm h)] using sendsTo_rename (swap u x) v u
    have total : ∑ x, sendsTo v x = 1 := Law.sum_mass ((representatives W).map (· v))
    rw [sum_congr rfl fun x _ => alike x] at total
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true] at total
    rw [eq_div_iff (by linarith)]
    linarith
  have often : 5 / 8 ≤ sendsTo o o := by
    have := le_sum_sendsTo_self (W := W)
    rw [sum_congr rfl fun v _ => stay v, sum_const, card_univ, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left this (by linarith)
  have rarely : (1 - sendsTo o o) / (Fintype.card W - 1) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  generalize (1 - sendsTo o o) / (Fintype.card W - 1) = p at move rarely
  refine ⟨sendsTo o o - p, by linarith, p, fun v u => ?_⟩
  split_ifs with h
  · rw [h, stay, add_sub_cancel]
  · rw [move h, add_zero]

variable {E : Type} [AddCommGroup E] [Module ℝ E] {Φ : E → ℝ}

omit [Nonempty W] in
/-- Jensen's inequality for a sum along a random map. -/
theorem convex_mean_le (convex : ConvexOn ℝ Set.univ Φ) (μ : Law (W → W)) (X : W → W → E) :
    Φ (∑ v, ∑ u, (μ.pr fun π => π v = u) • X v u) ≤ μ.ex fun π => Φ (∑ v, X v (π v)) := by
  classical
  have mean (v : W) : ∑ u, (μ.pr fun π => π v = u) • X v u = ∑ π, μ.mass π • X v (π v) := by
    simp only [Law.pr_eq_sum, sum_filter, sum_smul]
    rw [sum_comm]
    simp
  simp only [mean]
  rw [sum_comm, Law.ex_eq_sum_mass]
  simp only [← smul_sum]
  exact convex.map_sum_le (fun π _ => μ.mass_nonneg π) μ.sum_mass fun _ _ => trivial

/-- **Half a centered sum along a uniform permutation is more concentrated than the sum along a uniform function**, as
measured by any convex `Φ`. -/
theorem ex_perm_le_ex_function (four : 4 ≤ Fintype.card W) (X : W → W → E) (centered : ∀ v, ∑ a, X v a = 0)
    (convex : ConvexOn ℝ Set.univ Φ) :
    ((unif (Perm W)).ex fun S => Φ ((1 / 2 : ℝ) • ∑ v, X v (S v))) ≤ (unif (W → W)).ex fun F => Φ (∑ v, X v (F v)) := by
  classical
  obtain ⟨q, half, p, sends⟩ := sendsTo_eq four
  -- The claim holds with the factor `q`, by taking the mean over `π`.
  have at_q : ((unif (Perm W)).ex fun S => Φ (q • ∑ v, X v (S v))) ≤ (unif (W → W)).ex fun F => Φ (∑ v, X v (F v)) := by
    rw [← ex_comp_representatives]
    refine Law.ex_mono _ fun S => le_of_eq_of_le ?_ (convex_mean_le convex _ fun v u => X v (S u))
    rw [smul_sum]
    refine congrArg Φ (sum_congr rfl fun v _ => ?_)
    change _ = ∑ u, sendsTo v u • X v (S u)
    simp [sends, add_smul, sum_add_distrib, ← smul_sum, Equiv.sum_comp S (X v), centered]
  -- It holds with the factor 0, by taking the mean over `F`.
  have at_zero : Φ 0 ≤ (unif (W → W)).ex fun F => Φ (∑ v, X v (F v)) := by
    have uniform (v u : W) : ((unif (W → W)).pr fun F => F v = u) = 1 / Fintype.card W := by
      rw [unif_fun, Law.pr_pi_apply (fun _ => unif W) v (· = u), pr_unif_eq]
    simpa only [uniform, ← smul_sum, centered, smul_zero, sum_const_zero] using convex_mean_le convex (unif (W → W)) X
  -- And 1/2 lies between them.
  obtain ⟨θ, pos, le_one, eq⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * q = 1 / 2 :=
    have pos : 0 < q := by linarith
    ⟨1 / 2 / q, by positivity, (div_le_one pos).2 half, div_mul_cancel₀ _ pos.ne'⟩
  have between (y : E) : Φ ((1 / 2 : ℝ) • y) ≤ θ * Φ (q • y) + (1 - θ) * Φ 0 := by
    simpa only [smul_smul, eq, smul_zero, add_zero, smul_eq_mul] using
      convex.2 (Set.mem_univ (q • y)) (Set.mem_univ 0) pos (sub_nonneg.2 le_one) (add_sub_cancel θ 1)
  refine (Law.ex_mono _ fun S => between _).trans ?_
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_const]
  nlinarith

end SecretSBoxes.LowDegree
