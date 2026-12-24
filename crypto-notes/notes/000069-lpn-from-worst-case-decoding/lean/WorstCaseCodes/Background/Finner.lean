import Shared.Probability.Basic
import Shared.Probability.Concentration.Jensen

/-!
# Finner's inequality

A family of functions of independent variables is *read-`r`* if each variable affects at most `r` of them. Up to an `r`th
root, such functions behave as if they were independent. The proof applies Hölder's inequality to one variable at a time.
-/

noncomputable section
namespace WorstCaseCodes
open Finset Real

variable {A κ : Type} {n r : ℕ}

/-- Hölder's inequality with at most `r` factors. -/
private theorem holder_of_card_le (ν : Law A) {S : Finset κ} (few : #S ≤ r) {g : κ → A → ℝ} (nonneg : ∀ t a, 0 ≤ g t a) :
    (ν.ex fun a => ∏ t ∈ S, g t a ^ (r⁻¹ : ℝ)) ≤ ∏ t ∈ S, ν.ex (g t) ^ (r⁻¹ : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | nonempty
  · simp
  have mean (t) := ν.ex_nonneg _ (nonneg t)
  refine le_of_pow_le_pow_left₀ nonempty.card_pos.ne' (prod_nonneg fun t _ => rpow_nonneg (mean t) _)
    ((ν.holder_prod S _ fun t _ a _ => rpow_nonneg (nonneg t a) _).trans ?_)
  rw [← prod_pow]
  refine prod_le_prod₀ (fun t _ => ν.ex_nonneg _ fun a => pow_nonneg (rpow_nonneg (nonneg t a) _) _) fun t _ => ?_
  simp only [← rpow_natCast, ← rpow_mul (nonneg t _), ← rpow_mul (mean t)]
  exact ν.jensen_rpow_of_le_one (fun a _ => nonneg t a) (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (by rw [inv_mul_eq_div]; exact div_le_one_of_le₀ (Nat.cast_le.2 few) r.cast_nonneg)

/-- Constant factors need not be counted. -/
private theorem holder_of_few_vary (ν : Law A) {S : Finset κ} (varies : κ → Prop) [DecidablePred varies]
    (few : #{t ∈ S | varies t} ≤ r) {g : κ → A → ℝ} (nonneg : ∀ t a, 0 ≤ g t a)
    (constant : ∀ t, ¬varies t → ∀ a a', g t a = g t a') :
    (ν.ex fun a => ∏ t ∈ S, g t a ^ (r⁻¹ : ℝ)) ≤ ∏ t ∈ S, ν.ex (g t) ^ (r⁻¹ : ℝ) := by
  have rest (a) : ∏ t ∈ S with ¬varies t, g t a ^ (r⁻¹ : ℝ) = ∏ t ∈ S with ¬varies t, ν.ex (g t) ^ (r⁻¹ : ℝ) :=
    prod_congr rfl fun t ht => by rw [ν.ex_congr fun a' => constant t (mem_filter.1 ht).2 a' a, ν.ex_const]
  simp only [← prod_filter_mul_prod_filter_not S varies, rest, Law.ex_mul_const]
  exact mul_le_mul_of_nonneg_right (holder_of_card_le ν few nonneg)
    (prod_nonneg fun t _ => rpow_nonneg (ν.ex_nonneg _ (nonneg t)) _)

/-- **Finner's inequality.** The function `f t` depends only on the variables in `reads t`. -/
theorem finner (μ : Fin n → Law A) (S : Finset κ) (reads : κ → Finset (Fin n)) (few : ∀ i, #{t ∈ S | i ∈ reads t} ≤ r)
    (f : κ → (Fin n → A) → ℝ) (nonneg : ∀ t x, 0 ≤ f t x) (depends : ∀ t, DependsOn (f t) (reads t)) :
    ((Law.pi μ).ex fun x => ∏ t ∈ S, f t x ^ (r⁻¹ : ℝ)) ≤ ∏ t ∈ S, (Law.pi μ).ex (f t) ^ (r⁻¹ : ℝ) := by
  induction n with
  | zero => simp only [Law.pi_of_isEmpty μ Fin.elim0, Law.ex_pure, le_refl]
  | succ n ih =>
    simp only [Law.pi_finCons μ, Law.ex_bind, Law.ex_map]
    refine ((μ 0).ex_mono fun a => ih _ (fun t => {i | i.succ ∈ reads t}) (fun i => by simpa using few i.succ)
      (fun t x => f t (Fin.cons a x)) (fun t _ => nonneg t _)
      fun t x y agree => depends t (Fin.cases (by simp) (by simpa using agree))).trans ?_
    exact holder_of_few_vary (μ 0) (0 ∈ reads ·) (few 0) (fun t _ => Law.ex_nonneg _ _ fun _ => nonneg t _)
      fun t unread a a' => Law.ex_congr _ fun x => depends t (Fin.cases (absurd · unread) (by simp))

variable (μ : Fin n → Law A) (reads : κ → Finset (Fin n)) (E : κ → (Fin n → A) → Prop)

/-- Finner's inequality for events. -/
theorem finner_events (pos : 0 < r) (S : Finset κ) (few : ∀ i, #{t ∈ S | i ∈ reads t} ≤ r)
    (depends : ∀ t, DependsOn (E t) (reads t)) :
    ((Law.pi μ).pr fun x => ∀ t ∈ S, E t x) ^ r ≤ ∏ t ∈ S, (Law.pi μ).pr (E t) := by
  classical
  have nonneg (t x) : (0 : ℝ) ≤ if E t x then 1 else 0 := by split_ifs <;> norm_num
  have roots := finner μ S reads few _ nonneg fun t x y agree => if_congr (depends t agree).to_iff rfl rfl
  simp only [← Law.pr_eq] at roots
  have all := ((Law.pi μ).pr_le_ex (E := fun x => ∀ t ∈ S, E t x)
    (fun x => prod_nonneg fun t _ => rpow_nonneg (nonneg t x) _)
    fun x occur => (prod_eq_one fun t ht => by rw [ite_eq_left (occur t ht), one_rpow]).ge).trans roots
  refine (pow_le_pow_left₀ (Law.pr_nonneg _ _) all r).trans_eq ?_
  rw [← prod_pow]
  exact prod_congr rfl fun t _ => rpow_inv_natCast_pow (Law.pr_nonneg _ _) pos.ne'

/-- Of a read-`r` family of unlikely events, `r s` occur about as seldom as `s` independent ones would. -/
theorem finner_tail [Fintype κ] [∀ t x, Decidable (E t x)] (pos : 0 < r) (few : ∀ i, #{t | i ∈ reads t} ≤ r)
    (depends : ∀ t, DependsOn (E t) (reads t)) {p : ℝ} (nonneg : 0 ≤ p) (rare : ∀ t, (Law.pi μ).pr (E t) ≤ p) (s : ℕ) :
    ((Law.pi μ).pr fun x => r * s ≤ #{t | E t x}) ≤ 2 ^ Fintype.card κ * p ^ s := by
  have each (S : Finset κ) : ((Law.pi μ).pr fun x => #S = r * s ∧ ∀ t ∈ S, E t x) ≤ p ^ s := by
    by_cases size : #S = r * s
    · refine (Law.pr_mono _ fun _ => And.right).trans (le_of_pow_le_pow_left₀ pos.ne' (pow_nonneg nonneg s) ?_)
      calc _ ≤ ∏ t ∈ S, (Law.pi μ).pr (E t) := finner_events μ reads E pos S
              (fun i => (card_le_card (filter_subset_filter _ (subset_univ S))).trans (few i)) depends
        _ ≤ ∏ _t ∈ S, p := prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun t _ => rare t
        _ = _ := by rw [prod_const, size, mul_comm, pow_mul]
    · exact (Law.pr_eq_zero _ fun _ both => size both.1).trans_le (pow_nonneg nonneg s)
  refine le_trans (Law.pr_mono _ fun x many => ?_) (((Law.pi μ).pr_exists_le_card_mul_const each).trans_eq (by simp))
  obtain ⟨S, subset, size⟩ := exists_subset_card_eq many
  exact ⟨S, size, fun t ht => (mem_filter.1 (subset ht)).2⟩

end WorstCaseCodes
