import RandomFrege.Sensitivity.Fourier
import RandomFrege.Simple.Events
import Shared.Complexity.Boolean.FourierTail
/-!
# Few moves change a simple event (Lemma 9.2)

By (Overlap) and (Degree), a Fourier term of low degree is exposed to few moves. By the theorem of Linial, Mansour and
Nisan, a simple event has almost no other terms.
-/
noncomputable section
namespace RandomFrege
open Finset Complexity
variable {κ : Constants}

section
variable {Φ : SparseCNF κ} {α : Type}

/-- The expected number of moves that change `F`. -/
def meanSensitivity (F : Point Φ.Var → α) : ℝ := ∑ μ : Move Φ, Pr fun x => F (μ.act x) ≠ F x

/-- A pop or a resampling is a push run backward, so it is enough to understand pushes. -/
theorem meanSensitivity_le_of_pushes (F : Point Φ.Var → α) (cost : Finset Φ.Var → ℝ)
    (pushes : ∀ S a, Pr (fun x => F (push S a x) ≠ F x) / 2 ^ #S ≤ cost S) :
    meanSensitivity F ≤ 6 * ∑ v, cost {v} + ∑ C, cost (Φ.vars C) := by
  have backward (S : Finset Φ.Var) (a : Φ.Var → Bool) :
      Pr (fun x => (∀ v ∈ S, x v 0 = a v) ∧ F (pop S x) ≠ F x) ≤ cost S := by
    refine (Pr_mono fun x ⟨top, ne⟩ => ⟨top, ?_⟩).trans ((Pr_pop S a _).trans_le (pushes S a))
    simpa [push_pop subset_rfl top] using ne.symm
  have pops (v) : Pr (fun x => F (Move.act (.pop v) x) ≠ F x) ≤ 2 * cost {v} := by
    rw [two_mul]
    refine (Pr_le_add fun x ne => ?_).trans (add_le_add (backward {v} fun _ => false) (backward {v} fun _ => true))
    cases top : x v 0
    exacts [.inl ⟨by simpa, ne⟩, .inr ⟨by simpa, ne⟩]
  have pushes (v) : ∑ b, Pr (fun x => F (Move.act (.push v b) x) ≠ F x) ≤ 4 * cost {v} := by
    have one (b) := pushes {v} fun _ => b
    simp only [card_singleton] at one
    simp only [Fintype.sum_bool, Move.act]
    linarith [one true, one false]
  have resamplings (C) : Pr (fun x => F (Move.act (.resample C) x) ≠ F x) ≤ cost (Φ.vars C) := by
    refine (Pr_mono fun x ne => ?_).trans (backward _ (Φ.falsifying C))
    rw [Move.act] at ne
    split_ifs at ne with violated
    exacts [⟨violated, ne⟩, absurd rfl ne]
  have stay : Pr (fun x => F (Move.act (Φ := Φ) .stay x) ≠ F x) = 0 := Pr_eq_zero fun _ ne => ne rfl
  have kinds (φ : Move Φ → ℝ) : ∑ μ, φ μ = φ .stay +
      (∑ v, φ (.pop v) + (∑ v, ∑ b, φ (.push v b) + ∑ C, φ (.resample C))) := by
    simp only [← Move.kinds.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]
    rfl
  rw [meanSensitivity, kinds, stay]
  linarith [(sum_le_sum fun v _ => pops v).trans (mul_sum univ ..).ge,
    (sum_le_sum fun v _ => pushes v).trans (mul_sum univ ..).ge,
    sum_le_sum (s := univ) fun C _ => resamplings C]

/-- The total exposure of one Fourier term. Both (Degree) and (Overlap) are needed here. -/
theorem total_exposure_le (U : Finset Φ.Var) : 6 * ∑ v, exposure κ.q {v} U + ∑ C, exposure κ.q (Φ.vars C) U ≤
    ((6 * 2 ^ κ.q + (Φ.k + 1) ^ κ.q * Φ.k ^ κ.c + 1) * (#U + 1) ^ (κ.q + 1) : ℕ) := by
  have singles : ∑ v, exposure κ.q {v} U ≤ 2 ^ κ.q * #U :=
    calc _ ≤ ∑ v, if v ∈ U then (2 : ℝ) ^ κ.q else 0 := sum_le_sum fun v _ => by
          by_cases hv : v ∈ U <;> simp [exposure, hv, κ.q_pos.ne', one_add_one_eq_two]
      _ = _ := by simp [mul_comm]
  have degree : ∑ C, #(Φ.vars C ∩ U) ≤ #U * (2 ^ Φ.k * Φ.k ^ κ.c) :=
    calc _ = ∑ v ∈ U, #{C | v ∈ Φ.vars C} := by
          simp only [inter_comm _ U, ← filter_mem_eq_inter (s := U), card_filter]
          exact sum_comm
      _ ≤ _ := sum_le_card_nsmul _ _ _ fun v _ => Φ.degree v
  have clauses : ∑ C, exposure κ.q (Φ.vars C) U ≤ (Φ.k + 1) ^ κ.q * Φ.k ^ κ.c * #U + (#U + 1) ^ (κ.q + 1) := by
    simp only [exposure, Φ.card_vars, sum_add_distrib, ← mul_sum, sum_boole]
    refine add_le_add ?_ (by exact_mod_cast card_heavyClauses_le U)
    have degree : ∑ C, (#(Φ.vars C ∩ U) : ℝ) ≤ #U * (2 ^ Φ.k * Φ.k ^ κ.c) := by exact_mod_cast degree
    exact (mul_le_mul_of_nonneg_left degree (by positivity)).trans_eq (by field_simp)
  calc _ ≤ (((6 * 2 ^ κ.q + (Φ.k + 1) ^ κ.q * Φ.k ^ κ.c) * #U + (#U + 1) ^ (κ.q + 1) : ℕ) : ℝ) := by push_cast; linarith
    _ ≤ _ := Nat.cast_le.2 <| (Nat.add_le_add_right (Nat.mul_le_mul_left _
      ((Nat.le_succ _).trans (Nat.le_self_pow κ.q.succ_ne_zero _))) _).trans (Nat.succ_mul ..).ge

/-- The sensitivity is at most a polylogarithm times a moment of the Fourier weights. -/
theorem meanSensitivity_le_moment {h : ℕ} (f : (Φ.Var × Fin (h + 1) → Bool) → Bool) :
    meanSensitivity (fun x => f (topBits _ x)) ≤
      (8 * (6 * 2 ^ κ.q + (Φ.k + 1) ^ κ.q * Φ.k ^ κ.c + 1) : ℕ) * ∑ A, ((#A + 1) ^ (κ.q + 1) : ℕ) * weight f A :=
  calc _ ≤ _ := meanSensitivity_le_of_pushes _ _ (Pr_push_changes_le f κ.q)
    _ = ∑ A, 8 * weight f A *
        (6 * ∑ v, exposure κ.q {v} (A.image Prod.fst) + ∑ C, exposure κ.q (Φ.vars C) (A.image Prod.fst)) := by
      rw [sum_comm, sum_comm (s := (univ : Finset Φ.Clause)), mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun A _ => by rw [← mul_sum, ← mul_sum]; ring
    _ ≤ ∑ A, 8 * weight f A * ((6 * 2 ^ κ.q + (Φ.k + 1) ^ κ.q * Φ.k ^ κ.c + 1) * (#A + 1) ^ (κ.q + 1) : ℕ) :=
      sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ((total_exposure_le _).trans (Nat.cast_le.2
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ card_image_le) _))))
          (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun A _ => by push_cast; ring

end

/-- Equation (9.1), from the theorem of Linial, Mansour and Nisan. -/
theorem moment_le {β : Type} [Fintype β] {f : (β → Bool) → Bool} {s d t : ℕ} (circuit : InSizeDepth .andOr f s (d + 1))
    (pos : 1 ≤ t) (j : ℕ) : ∑ A, ((#A + 1) ^ j : ℕ) * weight f A ≤
      ((4 * (10 * t) ^ (d + 1)) ^ j : ℕ) * (unif _).pr (f · = true) + ((Fintype.card β + 1) ^ j : ℕ) * (s / 2 ^ t) := by
  have total : ∑ A, weight f A = (unif _).pr (f · = true) := by
    simp only [weight, Cube.parseval, Law.pr_eq]
    exact Law.ex_congr _ fun y => by split_ifs <;> norm_num
  have tail : ∑ A : Finset β with 4 * (10 * t) ^ (d + 1) ≤ #A, weight f A ≤ s / 2 ^ t :=
    circuit.fourier_tail pos (φ := fun b => if b then 1 else 0) fun b => by cases b <;> simp
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _)))
  rw [← total, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun A _ => ?_
  split_ifs with large
  · rw [← add_mul, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2
      (le_add_left (Nat.pow_le_pow_left (Nat.succ_le_succ (card_le_univ A)) _)))
      (sq_nonneg _)
  · rw [mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_left (not_le.1 large) _)) (sq_nonneg _)

/-- **Lemma 9.2.** The expected number of moves that change a simple event is at most a polylogarithm times its
probability, up to an error that is as small as we please on the quasipolynomial scale. -/
theorem Simple.boundary {ι : Type*} {Φ : ι → SparseCNF κ} {E : ∀ i, Point (Φ i).Var → Prop} (h : Simple Φ E) {t : ι → ℕ}
    (ht : Polylog Φ t) : ∃ D, Polylog Φ D ∧ ∀ i, meanSensitivity (E i) ≤ D i * Pr (E i) + 1 / 2 ^ t i := by
  obtain ⟨c, decided⟩ := h
  let factor (i) := 8 * (6 * 2 ^ κ.q + ((Φ i).k + 1) ^ κ.q * (Φ i).k ^ κ.c + 1)
  have polylog : Polylog Φ factor :=
    (Polylog.const 8).mul (((Polylog.const _).add
      (((Polylog.width.add (.const 1)).pow _).mul (Polylog.width.pow _))).add (.const 1))
  -- The Fourier tail must pay for `2 ^ e` as well as for `2 ^ t`.
  obtain ⟨e, he, loss⟩ := (polylog.quasipoly.mul ((((Quasipoly.vars.mul (.const (c + 1))).add (.const 1)).pow
    (.const (κ.q + 1))).mul (Polylog.width.pow c).two_pow)).exponent
  refine ⟨_, polylog.mul (((Polylog.const 4).mul
    (((Polylog.const 10).mul ((he.add (.const 1)).add ht)).pow (c + 1))).pow (κ.q + 1)),
    fun i => ?_⟩
  obtain ⟨f, circuit, spec⟩ := (decided i).mono c.le_succ le_rfl c.le_succ
  have same : meanSensitivity (E i) = meanSensitivity fun x => f (topBits _ x) :=
    sum_congr rfl fun μ _ => Pr_congr fun x => by simp [spec]
  rw [same, Pr_congr spec, Pr_topBits _ (f · = true)]
  refine ((meanSensitivity_le_moment f).trans (mul_le_mul_of_nonneg_left
    (moment_le (t := e i + 1 + t i) circuit (by omega) _) (Nat.cast_nonneg _))).trans ?_
  rw [mul_add ((factor i : ℕ) : ℝ), ← mul_assoc, ← Nat.cast_mul]
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc, ← mul_div_assoc, pow_add (2 : ℝ) _ (t i), ← div_div, Fintype.card_prod, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 ?_) (by positivity)
  exact_mod_cast (loss i).trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))

end RandomFrege
