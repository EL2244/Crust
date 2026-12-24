import MirrorTheory.Statements
import MirrorTheory.Systems.Rigid
/-!
# What a union bound gives (Proposition 5.1 and Remark 5.4)

A set of `ν` points misses `σ` earlier points with probability at least `1 - ν σ / N`, and `ν` loose points fit with probability
`(N - σ)_ν / N ^ ν`. Below the birthday bound the first is the larger, and beyond it the first is not much smaller.
-/
noncomputable section
open Finset
open Fintype (card)

namespace MirrorTheory

/-! ## Loose points -/

/-- The probability that `ν` loose points avoid each other and `σ` earlier points. -/
def looseFit (N σ ν : ℕ) : ℝ := (N - σ).descFactorial ν / (N : ℝ) ^ ν

theorem looseFit_nonneg (N σ ν : ℕ) : 0 ≤ looseFit N σ ν := by unfold looseFit; positivity

theorem looseFit_add (N σ ν ν' : ℕ) : looseFit N σ (ν + ν') = looseFit N σ ν * looseFit N (σ + ν) ν' := by
  rw [looseFit, looseFit, looseFit, ← Nat.descFactorial_mul_descFactorial (ν.le_add_right ν'), Nat.add_sub_cancel_left,
    Nat.sub_sub, Nat.cast_mul]
  ring

theorem looseFit_le_of_sq_le {N σ ν : ℕ} (hN : 0 < N) (h : (σ + ν) ^ 2 ≤ N) : looseFit N σ ν ≤ 1 - ν * σ / N := by
  induction ν with
  | zero => simp [looseFit]
  | succ ν ih =>
    have pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h : (σ + ν) ^ 2 ≤ N := (Nat.pow_le_pow_left (by omega) 2).trans h
    have room : σ + ν ≤ N := (Nat.le_self_pow two_ne_zero _).trans h
    have small : (σ * (σ + ν) / N : ℝ) ≤ 1 :=
      (div_le_one pos).2 (by exact_mod_cast (Nat.mul_le_mul_right _ (σ.le_add_right ν)).trans (sq (σ + ν) ▸ h))
    calc looseFit N σ (ν + 1) ≤ (1 - ν * σ / N) * looseFit N (σ + ν) 1 :=
          (looseFit_add ..).trans_le (mul_le_mul_of_nonneg_right (ih h) (looseFit_nonneg ..))
      _ = 1 - (ν + 1 : ℕ) * σ / N - ν / N * (1 - σ * (σ + ν) / N) := by
          rw [looseFit, Nat.descFactorial_one, Nat.cast_sub room]
          push_cast
          field_simp
          ring
      _ ≤ _ := sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.2 small))

theorem one_add_mul_looseFit_le {N σ : ℕ} (hN : 0 < N) (hσ : σ ≤ N) (ν : ℕ) : (1 + ν * σ / N) * looseFit N σ ν ≤ 1 := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have le_exp := calc
    looseFit N σ ν ≤ (((N - σ : ℕ) : ℝ) / N) ^ ν := by
      rw [looseFit, div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ _) (by positivity)
    _ ≤ Real.exp (-(σ / N)) ^ ν := pow_le_pow_left₀ (by positivity)
      (by rw [Nat.cast_sub hσ, ← one_sub_div pos.ne']; exact Real.one_sub_le_exp_neg _) ν
  calc _ ≤ Real.exp (ν * σ / N) * Real.exp (-(σ / N)) ^ ν :=
        mul_le_mul (add_comm _ (1 : ℝ) ▸ Real.add_one_le_exp _) le_exp (looseFit_nonneg ..) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]; ring

/-! ## Rigid sets -/

namespace Glued
variable {G V ι : Type} [Group G] [Fintype G] [Fintype V] [Fintype ι] [DecidableEq ι] (X : Glued G V ι)

/-- No two points of the sets in `t` collide. -/
def Apart (t : Finset ι) (g : ι → G) : Prop := ∀ a b, X.part a ∈ t → X.part b ∈ t → X.throw g a = X.throw g b → a = b

/-- Each pair of a new point and an earlier point rules out one translation of the new set. -/
theorem pr_apart_insert (hX : X.NonDegenerate) {t : Finset ι} {j : ι} (hj : j ∉ t) :
    (unif (ι → G)).pr (X.Apart t) * (1 - #(X.points j) * (∑ i ∈ t, #(X.points i) : ℕ) / card G) ≤
      (unif (ι → G)).pr (X.Apart (insert j t)) := by
  classical
  rw [unif_fun, Law.pr_pi_update _ j (X.Apart (insert j t)), Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun g => ?_
  split_ifs with apart
  swap
  · simpa using Law.pr_nonneg _ _
  let blocked := (X.points j ×ˢ t.biUnion X.points).image fun x => X.throw g x.2 * (X.offset x.1)⁻¹
  have few : #blocked ≤ #(X.points j) * ∑ i ∈ t, #(X.points i) :=
    card_image_le.trans ((card_product _ _).trans_le (Nat.mul_le_mul_left _ card_biUnion_le))
  calc _ ≤ (unif G).pr (· ∉ blocked) := by
        rw [Law.pr_not, pr_unif_mem, one_mul]
        exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast few) (Nat.cast_nonneg _)) 1
    _ ≤ _ := Law.pr_mono _ fun x free a b ha hb => by
        have old {a : V} (h : X.part a ∈ t) : X.throw (Function.update g j x) a = X.throw g a := by
          rw [throw, throw, Function.update_of_ne (ne_of_mem_of_not_mem h hj)]
        have misses {a b : V} (ha : X.part a = j) (hb : X.part b ∈ t) :
            X.throw (Function.update g j x) a ≠ X.throw (Function.update g j x) b := fun e =>
          free (mem_image.2 ⟨(a, b), by simp [ha, hb], by rw [← old hb, ← e]; simp [throw, ha]⟩)
        obtain ha | ha := mem_insert.1 ha <;> obtain hb | hb := mem_insert.1 hb
        · exact fun e => hX a b (ha.trans hb.symm) (by simpa [throw, ha, hb] using e)
        · exact fun e => (misses ha hb e).elim
        · exact fun e => (misses hb ha e.symm).elim
        · rw [old ha, old hb]
          exact apart a b ha hb

/-- If the union bound loses at most a fraction `ε` for each point against loose points, then these losses add up. -/
theorem noCollision_ge (hX : X.NonDegenerate) {ε : ℝ} (hε : 0 ≤ ε)
    (step : ∀ j σ ν, #(X.points j) = ν → σ + ν ≤ card V → ε * ν ≤ 1 →
      (1 - ε * ν) * looseFit (card G) σ ν ≤ 1 - ν * σ / card G) :
    (1 - ε * card V) * looseFit (card G) 0 (card V) ≤ X.noCollision := by
  suffices ∀ t : Finset ι, (1 - ε * (∑ i ∈ t, #(X.points i) : ℕ)) * looseFit (card G) 0 (∑ i ∈ t, #(X.points i)) ≤
      (unif (ι → G)).pr (X.Apart t) from
    X.sum_card_points ▸ (this univ).trans (Law.pr_mono _ fun g h a b => h a b (mem_univ _) (mem_univ _))
  intro t
  induction t using Finset.induction_on with
  | empty => rw [Law.pr_eq_one _ (by simp [Apart])]; simp [looseFit]
  | insert j t hj ih =>
    have total := (sum_le_sum_of_subset (subset_univ (insert j t))).trans_eq X.sum_card_points
    have union := X.pr_apart_insert hX hj
    have step := step j (∑ i ∈ t, #(X.points i)) _ rfl
    rw [sum_insert hj, add_comm] at total ⊢
    generalize ∑ i ∈ t, #(X.points i) = σ, #(X.points j) = ν at ih total union step ⊢
    have hσ : 0 ≤ ε * σ := by positivity
    have hν : 0 ≤ ε * ν := by positivity
    rw [Nat.cast_add]
    obtain trivial | small := le_total (1 - ε * (σ + ν)) 0
    · exact (mul_nonpos_of_nonpos_of_nonneg trivial (looseFit_nonneg ..)).trans (Law.pr_nonneg _ _)
    calc _ ≤ (1 - ε * σ) * (1 - ε * ν) * looseFit (card G) 0 (σ + ν) :=
          mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hσ hν]) (looseFit_nonneg ..)
      _ = (1 - ε * σ) * looseFit (card G) 0 σ * ((1 - ε * ν) * looseFit (card G) σ ν) := by rw [looseFit_add, zero_add]; ring
      _ ≤ _ := mul_le_mul ih (step total (by linarith)) (mul_nonneg (by linarith) (looseFit_nonneg ..)) (Law.pr_nonneg _ _)
      _ ≤ _ := union

end Glued

/-! ## Systems -/

theorem birthday_range_with_cycles : BirthdayRangeWithCycles := by
  intro G _ _ p e S ⟨P, hP⟩ hS small
  obtain ⟨k, X, h, -⟩ := hP.exists_describes
  have bound := X.noCollision_ge (h.nonDegenerate hS) le_rfl fun _ σ ν _ total _ => by
    simpa using looseFit_le_of_sq_le Fintype.card_pos ((Nat.pow_le_pow_left (by simpa using total) 2).trans small)
  exact h.le_card_solutions (bound.trans_eq' (by simp [looseFit]))

theorem birthday_range : BirthdayRange := fun G _ _ p e S acyclic =>
  birthday_range_with_cycles G p e S (S.exists_solution acyclic)

/-- The approximate bound that Remark 5.4 quotes from the literature. -/
theorem System.union_bound {G : Type} [Group G] [Fintype G] {p e : ℕ} (S : System G (Fin p) (Fin e)) (acyclic : S.IsAcyclic)
    (hS : S.NonDegenerate) : (1 - S.maxSize * (p : ℝ) ^ 3 / (card G : ℝ) ^ 2) * S.average ≤ S.distinctSolutions := by
  obtain crowded | room := lt_or_ge (card G) p
  · simp [average, Nat.descFactorial_of_lt crowded]
  obtain ⟨k, X, h⟩ := S.exists_describes acyclic
  rw [average, ← mul_div_assoc]
  refine h.le_card_solutions ((X.noCollision_ge (h.nonDegenerate hS) (ε := S.maxSize * (p / card G) ^ 2)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) fun j σ ν size total small => ?_).trans_eq' ?_)
  · rw [Fintype.card_fin] at total
    have hν : (ν : ℝ) ≤ S.maxSize := Nat.cast_le.2 (size ▸ h.card_le_maxSize j)
    have hσ : (σ : ℝ) ≤ p := Nat.cast_le.2 (by omega)
    have loose := one_add_mul_looseFit_le (N := card G) (σ := σ) Fintype.card_pos (by omega) ν
    generalize card G = N at *
    have square : (ν * σ / N : ℝ) ^ 2 ≤ S.maxSize * (p / N) ^ 2 * ν := calc
      _ = (ν * (σ / N) ^ 2 * ν : ℝ) := by ring
      _ ≤ _ := by gcongr
    generalize (ν * σ / N : ℝ) = x at *
    have hx : 0 ≤ 1 - x := by linarith [sq_nonneg (1 - x)]
    linarith [mul_le_mul_of_nonneg_left loose hx, mul_le_mul_of_nonneg_right square (looseFit_nonneg N σ ν)]
  · rw [looseFit, Fintype.card_fin, Nat.sub_zero]
    ring

end MirrorTheory
