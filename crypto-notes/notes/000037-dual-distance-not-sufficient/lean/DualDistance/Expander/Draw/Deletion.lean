import DualDistance.Expander.Draw.Model

/-!
# Deleting equations

Step 4 of Lemma 6.3. We delete the equations that contain a variable of degree above `8 k κ`, and those that contain a
variable of a bad set. On average, each rule removes at most an eighth of the equations.
-/

noncomputable section
namespace DualDistance.SiteGraph
open Finset

variable {Q k κ ℓ : ℕ} {Γ : SiteGraph Q} {ε : ℝ}

namespace Outcome
variable (ω : Γ.Outcome k κ ℓ)

/-- The number of equations that contain the variable `x`, before any deletion. -/
def degree (x : Γ.Variable k ℓ) : ℕ := #{e | x ∈ ω.vars e}

/-- The equation contains a variable of degree above `8 k κ`. -/
abbrev Busy (e : Γ.Equation κ ℓ) : Prop := ∃ x ∈ ω.vars e, 8 * k * κ < ω.degree x

variable (ε) in
/-- The equations that remain. -/
def kept : Finset (Γ.Equation κ ℓ) := {e | ∀ x ∈ ω.vars e, ω.degree x ≤ 8 * k * κ ∧ x ∉ ω.badVars ε}

theorem card_not_busy_le (x : Γ.Variable k ℓ) : #{e | x ∈ ω.vars e ∧ ¬ ω.Busy e} ≤ 8 * k * κ := by
  by_cases! low : ω.degree x ≤ 8 * k * κ
  · exact (card_le_card (monotone_filter_right _ fun _ _ => And.left)).trans low
  · rw [filter_false_of_mem fun e _ he => he.2 ⟨x, he.1, low⟩]
    exact Nat.zero_le _

theorem card_kept_star_le (x : Γ.Variable k ℓ) : #{e ∈ ω.kept ε | x ∈ ω.vars e} ≤ 8 * k * κ := by
  refine (card_le_card fun e he => ?_).trans (ω.card_not_busy_le x)
  simp only [kept, mem_filter, mem_univ, true_and] at he ⊢
  exact ⟨he.2, fun ⟨y, hy, high⟩ => high.not_ge (he.1 y hy).1⟩

theorem excess_kept_le (hε : 0 ≤ ε) {U : Finset (Γ.Variable k ℓ)} (small : Q * #U ≤ Γ.size) :
    excess (fun e : ω.kept ε => ω.vars e) U ≤ (1 + ε) * #U :=
  excess_le_of_avoid hε fun _ hW critical _ he x hx hxW => ((mem_filter.1 he).2 x hx).2 <|
    Bad.subset_badVars ⟨(Nat.mul_le_mul_left Q (card_le_card hW)).trans small, critical⟩ hxW

/-- An equation is kept, or busy, or one of the few others that contain a variable of a bad set. -/
theorem card_le_card_kept_add :
    Fintype.card (Γ.Equation κ ℓ) ≤ #(ω.kept ε) + #{e | ω.Busy e} + #(ω.badVars ε) * (8 * k * κ) := by
  have cover : univ ⊆ ω.kept ε ∪ univ.filter ω.Busy ∪
      (ω.badVars ε).biUnion fun x => {e | x ∈ ω.vars e ∧ ¬ ω.Busy e} := fun e _ => by
    simp only [kept, Busy, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
    grind
  exact (card_le_card cover).trans <| (card_union_le _ _).trans <| Nat.add_le_add (card_union_le _ _) <|
    card_biUnion_le_card_mul _ _ _ fun x _ => ω.card_not_busy_le x

end Outcome

variable [NeZero Q] [NeZero ℓ]

/-- On average, `κ` equations make any given choice. -/
theorem sum_mass_pick (c : Γ.Hub × Fin ℓ) : ∑ e : Γ.Equation κ ℓ, (Γ.pick ℓ e.1).mass c = κ := by
  have hubs : ∑ g, (Γ.neighbour g).mass c.1 = 1 := by simp [Law.mass_def, Law.pr_eq, Γ.sum_ex_neighbour]
  simp [pick, Law.mass_prod, mass_unif, Fintype.sum_prod_type_right, ← sum_mul, hubs, NeZero.ne ℓ]

/-- Each variable of an equation is in at most `κ` other equations on average. -/
theorem ex_card_sharing_le (e : Γ.Equation κ ℓ) (i : Fin k) :
    (Γ.draw k κ ℓ).ex (fun ω => #{e' ∈ univ.erase e | ω e' i = ω e i}) ≤ κ := by
  have independent (e') (ne : e' ∈ univ.erase e) : (Γ.draw k κ ℓ).pr (fun ω => ω e' i = ω e i) =
      (Γ.draw k κ ℓ).ex fun ω => (Γ.pick ℓ e'.1).mass (ω e i) := by
    rw [draw, Law.pr_pi_update _ e']
    refine Law.ex_congr _ fun ω => ?_
    simp only [Function.update_self, Function.update_of_ne (ne_of_mem_erase ne).symm]
    exact Law.pr_pi_apply (fun _ => Γ.pick ℓ e'.1) i (· = ω e i)
  rw [Law.ex_card_filter, sum_congr rfl independent, ← Law.ex_sum]
  exact Law.ex_le_const _ fun ω =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Law.mass_nonneg _ _).trans_eq (sum_mass_pick _)

/-- By Markov's inequality, an equation rarely contains a variable of high degree. -/
theorem pr_busy_le (hk : 0 < k) (hκ : 0 < κ) (e : Γ.Equation κ ℓ) : (Γ.draw k κ ℓ).pr (·.Busy e) ≤ 1 / 8 := by
  let sharing (i : Fin k) (ω : Γ.Outcome k κ ℓ) : ℝ := #{e' ∈ univ.erase e | ω e' i = ω e i}
  have many (ω : Γ.Outcome k κ ℓ) : ω.Busy e → 8 * k * κ ≤ ∑ i, sharing i ω := by
    rintro ⟨x, hx, high⟩
    obtain ⟨i, rfl⟩ := mem_chosenVars.1 hx
    have same (e') : chosen i (ω e i) ∈ ω.vars e' ↔ ω e' i = ω e i := by
      simp [Outcome.vars, mem_chosenVars, chosen, Prod.ext_iff, and_assoc]
    refine le_trans ?_ (single_le_sum (f := (sharing · ω)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i))
    simp only [Outcome.degree, same] at high
    simp only [sharing, filter_erase]
    exact_mod_cast (Nat.le_sub_one_of_lt high).trans pred_card_le_card_erase
  refine ((Law.pr_mono _ many).trans
    (Law.pr_ge_le _ (fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))).trans ?_
  rw [Law.ex_sum, div_le_iff₀ (by positivity)]
  exact (sum_le_sum fun i _ => ex_card_sharing_le e i).trans_eq (by simp; ring)

/-- **Step 4.** In some outcome, at least half of the equations remain. -/
theorem exists_half_kept (hk : 0 < k) (hκ : 0 < κ) (hℓ : 64 * k ^ 2 ≤ (ℓ : ℝ))
    (few_bad : (Γ.draw k κ ℓ).ex (fun ω => #(ω.badVars ε)) ≤ k * Γ.size) :
    ∃ ω ∈ (Γ.draw k κ ℓ).support, κ * ℓ * Γ.size ≤ 2 * #(ω.kept ε) := by
  obtain ⟨ω, hω, above_mean⟩ := (Γ.draw k κ ℓ).exists_mem_ex_le fun ω => #(ω.kept ε)
  have total : (Fintype.card (Γ.Equation κ ℓ) : ℝ) = κ * ℓ * Γ.size := by simp [size, mul_comm]
  have few_busy : (Γ.draw k κ ℓ).ex (fun ω => #{e | ω.Busy e}) ≤ κ * ℓ * Γ.size * (1 / 8) := by
    rw [Law.ex_card_filter, ← total]
    exact (sum_le_sum fun e _ => pr_busy_le hk hκ e).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  have count := (Γ.draw k κ ℓ).const_le_ex fun ω => (Nat.cast_le (α := ℝ)).2 (ω.card_le_card_kept_add (ε := ε))
  simp only [total, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Law.ex_add, Law.ex_mul_const] at count
  have few_near_bad : (Γ.draw k κ ℓ).ex (fun ω => #(ω.badVars ε)) * (8 * k * κ) ≤ κ * ℓ * Γ.size * (1 / 8) := by
    linear_combination 8 * k * κ * few_bad + κ * Γ.size / 8 * hℓ
  have nonneg : (0 : ℝ) ≤ κ * ℓ * Γ.size := by positivity
  exact ⟨ω, hω, (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith)⟩

end DualDistance.SiteGraph
