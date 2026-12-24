import OneKey.Game.Advantage
import OneKey.Game.History

/-!
# Supermartingales along a history

In the ideal world, the answer to a new query is uniform among the values that are still possible, because exchanging two
of them maps the worlds that agree with the history to themselves.
-/

namespace OneKey
open Cryptography Equiv Finset

variable {ι X α : Type} [DecidableEq ι] [DecidableEq X] {D : QueryAlg (ι × Bool × X) X α} {budget : ι → ℕ}

/-- The world in which the outputs `v` and `y` of `σ` have changed places. -/
def exchange (σ : Letter ι) (v y : X) (ω : World ι X) : World ι X :=
  Function.update ω σ.1 (if σ.2 then swap v y * ω σ.1 else ω σ.1 * swap v y)

theorem exchange_involutive (σ : Letter ι) (v y : X) : (exchange σ v y).Involutive := fun ω => by
  obtain ⟨i, _ | _⟩ := σ <;> simp [exchange]

theorem perm_exchange (σ : Letter ι) (v y : X) (ω : World ι X) : (exchange σ v y ω).perm σ = swap v y * ω.perm σ := by
  obtain ⟨i, _ | _⟩ := σ <;> ext x <;> simp [exchange, World.perm, Perm.mul_def]

theorem consistent_exchange {σ : Letter ι} {v y : X} {ω : World ι X} {h : History ι X} (c : Consistent ω h)
    (hv : v ∉ outputs (table h σ)) (hy : y ∉ outputs (table h σ)) : Consistent (exchange σ v y ω) h := by
  have kept := perm_exchange σ v y ω ▸ (contains_swap_mul hv hy).2 (c.contains σ)
  rintro ⟨τ, a, b⟩ hs
  by_cases same : τ.1 = σ.1
  · obtain rfl | rfl := Letter.fst_eq_iff.1 same
    · exact kept (a, b) (mem_table.2 (.inl hs))
    · rw [World.perm_inv, symm_apply_eq]
      exact (kept (b, a) (mem_table.2 (.inr hs))).symm
  · simpa only [World.perm, exchange, Function.update_of_ne same] using c _ hs

variable [Fintype ι] [Fintype X]

open Classical in
/-- The part of the expectation of `φ` that comes from the worlds that agree with `h`. -/
private noncomputable def exOn (h : History ι X) (φ : World ι X → ℝ) : ℝ :=
  (unif (World ι X)).ex fun ω => if Consistent ω h then φ ω else 0

omit [DecidableEq ι] [DecidableEq X] in
private theorem exOn_mono (h : History ι X) {φ ψ : World ι X → ℝ} (le : ∀ ω, Consistent ω h → φ ω ≤ ψ ω) :
    exOn h φ ≤ exOn h ψ :=
  Law.ex_mono _ fun ω => by split_ifs with c; exacts [le ω c, le_rfl]

private theorem exOn_answer {h : History ι X} {σ : Letter ι} {x : X} (new : x ∉ inputs (table h σ))
    (φ : World ι X → X → ℝ) : exOn h (fun ω => φ ω (ω.perm σ x)) = ∑ y ∈ free h σ, exOn (⟨σ, x, y⟩ :: h) (φ · y) := by
  have cons (ω : World ι X) (y : X) : Consistent ω (⟨σ, x, y⟩ :: h) ↔ ω.perm σ x = y ∧ Consistent ω h :=
    List.forall_mem_cons
  simp only [exOn, ← Law.ex_sum]
  refine Law.ex_congr _ fun ω => ?_
  by_cases c : Consistent ω h
  · have : ω.perm σ x ∈ free h σ := mem_compl.2 (mt (c.contains σ).apply_mem_outputs.1 new)
    simp [cons, c, this]
  · simp [cons, c]

/-- **The answer to a new query is uniform.** -/
private theorem exOn_answer_le {h : History ι X} {σ : Letter ι} {x : X} (new : x ∉ inputs (table h σ)) (φ : X → ℝ) {b : ℝ}
    (le : ∑ y ∈ free h σ, φ y ≤ #(free h σ) * b) : exOn h (fun ω => φ (ω.perm σ x)) ≤ exOn h fun _ => b := by
  have const (h : History ι X) (b : ℝ) : exOn h (fun _ => b) = (unif (World ι X)).pr (Consistent · h) * b := by
    classical
    rw [exOn, Law.ex_ite, mul_zero, add_zero]
  have likely : ∀ y ∈ free h σ, ∀ y' ∈ free h σ, (unif (World ι X)).pr (Consistent · (⟨σ, x, y⟩ :: h)) ≤
      (unif (World ι X)).pr (Consistent · (⟨σ, x, y'⟩ :: h)) := fun y hy y' hy' => by
    refine le_trans (Law.pr_mono _ fun ω c => ?_) (pr_unif_comp (law_bijective (exchange_involutive σ y y').bijective) _).le
    obtain ⟨answer : ω.perm σ x = y, past⟩ := List.forall_mem_cons.1 c
    refine List.forall_mem_cons.2 ⟨?_, consistent_exchange past (mem_compl.1 hy) (mem_compl.1 hy')⟩
    rw [perm_exchange, Perm.mul_apply, answer, swap_apply_left]
  rw [exOn_answer new fun _ => φ, exOn_answer new fun _ _ => b]
  obtain empty | ⟨y, hy⟩ := (free h σ).eq_empty_or_nonempty
  · rw [empty, sum_empty, sum_empty]
  have total (φ : X → ℝ) : ∑ y' ∈ free h σ, exOn (⟨σ, x, y'⟩ :: h) (fun _ => φ y') =
      (unif (World ι X)).pr (Consistent · (⟨σ, x, y⟩ :: h)) * ∑ y' ∈ free h σ, φ y' := by
    rw [mul_sum]
    exact sum_congr rfl fun y' hy' => by rw [const, le_antisymm (likely y' hy' y hy) (likely y hy y' hy')]
  rw [total φ, total fun _ => b, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left le (Law.pr_nonneg _ _)

/-- If no query raises a potential on average, then no distinguisher does. -/
theorem ex_potential_le (hD : Within D budget) (Φ : History ι X → ℝ)
    (step : ∀ h σ x, Fintype.card X < #(free h σ) + budget σ.1 →
      ∑ y ∈ free h σ, Φ (⟨σ, x, y⟩ :: h) ≤ #(free h σ) * Φ h) :
    ((unif (World ι X)).ex fun ω => Φ (history D ω)) ≤ Φ [] := by
  suffices ∀ h, Within D (fun i => budget i - used h i) → exOn h (fun ω => Φ (extend ω D h)) ≤ exOn h fun _ => Φ h by
    simpa [exOn, Consistent, history] using this [] hD
  clear hD
  induction D with
  | ret => exact fun _ _ => le_rfl
  | ask q next ih =>
    obtain ⟨i, d, x⟩ := q
    intro h left
    by_cases old : x ∈ inputs (table h (i, d))
    · obtain ⟨y, hy⟩ := mem_inputs.1 old
      refine le_trans (exOn_mono h fun ω c => ?_) (ih y h fun j => ((left j).2 y).mono (Nat.sub_le _ _))
      rw [extend, ite_eq_left old, c.contains _ _ hy]
    · have room : Fintype.card X < #(free h (i, d)) + budget i := by
        have paid : 1 ≤ budget i - used h i := by simpa using (left i).1
        have seen : #(outputs (table h (i, d))) ≤ used h i := card_image_le.trans (card_table_le_used h (i, d))
        rw [free, card_compl]
        omega
      refine le_trans ?_ (exOn_answer_le old _ (step h (i, d) x room))
      simp only [extend, ite_eq_right old]
      rw [exOn_answer old fun ω y => Φ (extend ω (next y) (⟨(i, d), x, y⟩ :: h)),
        exOn_answer old fun ω y => Φ (⟨(i, d), x, y⟩ :: h)]
      refine sum_le_sum fun y _ => ih y _ fun j => ?_
      simpa only [used_cons, Nat.sub_add_eq] using (left j).2 y

omit [DecidableEq X] in
private theorem sum_exp_score_le {Y : X → ℝ} (nonneg : ∀ y, 0 ≤ Y y) (le_one : ∀ y, Y y ≤ 1) {F : Finset X} {N' t : ℝ}
    (pos : 0 < N') (room : N' ≤ #F) (ht : 0 ≤ t) :
    ∑ y ∈ F, Real.exp (t * Y y) ≤ #F * Real.exp ((Real.exp t - 1) / N' * ∑ y, Y y) := by
  have gain : 0 ≤ Real.exp t - 1 := sub_nonneg.2 (Real.one_le_exp ht)
  have total : 0 ≤ ∑ y, Y y := sum_nonneg fun y _ => nonneg y
  have chord (y : X) : Real.exp (t * Y y) ≤ 1 + (Real.exp t - 1) * Y y := by
    have := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ 0) (nonneg y) (sub_nonneg.2 (le_one y)) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_comm (Y y)] at this
    linarith
  calc _ ≤ ∑ y ∈ F, (1 + (Real.exp t - 1) * Y y) := sum_le_sum fun y _ => chord y
    _ = #F + (Real.exp t - 1) * ∑ y ∈ F, Y y := by simp [sum_add_distrib, mul_sum]
    _ ≤ #F + (Real.exp t - 1) * ∑ y, Y y :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun y _ _ => nonneg y) gain)
    _ = #F + N' * ((Real.exp t - 1) / N' * ∑ y, Y y) := by field_simp
    _ ≤ #F + #F * ((Real.exp t - 1) / N' * ∑ y, Y y) := by gcongr
    _ = #F * ((Real.exp t - 1) / N' * ∑ y, Y y + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

/-- The exponential supermartingale. Each query to a permutation in `J` scores `Y ∈ [0, 1]`. At least `N'` answers are
possible, so its expected score is at most the sum over all answers divided by `N'`. -/
theorem ex_exp_score_le_one (hD : Within D budget) (J : Finset ι) (Y : History ι X → Step ι X → ℝ)
    (silent : ∀ past s, s.letter.1 ∉ J → Y past s = 0) (nonneg : ∀ past s, 0 ≤ Y past s) (le_one : ∀ past s, Y past s ≤ 1)
    {N' t : ℝ} (pos : 0 < N') (room : ∀ i ∈ J, N' + budget i ≤ Fintype.card X) (ht : 0 ≤ t) :
    ((unif (World ι X)).ex fun ω => Real.exp (t * sumAlong Y (history D ω) -
      (Real.exp t - 1) / N' * sumAlong (fun past s => ∑ y, Y past ⟨s.letter, s.query, y⟩) (history D ω))) ≤ 1 := by
  let Φ (h : History ι X) := Real.exp (t * sumAlong Y h -
    (Real.exp t - 1) / N' * sumAlong (fun past s => ∑ y, Y past ⟨s.letter, s.query, y⟩) h)
  have cons (h σ x y) : Φ (⟨σ, x, y⟩ :: h) =
      Real.exp (t * Y h ⟨σ, x, y⟩) / Real.exp ((Real.exp t - 1) / N' * ∑ y, Y h ⟨σ, x, y⟩) * Φ h := by
    simp only [Φ, sumAlong, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  refine (ex_potential_le hD Φ fun h σ x left => ?_).trans (by simp [Φ, sumAlong])
  by_cases scores : σ.1 ∈ J
  · have left' : (Fintype.card X : ℝ) < #(free h σ) + budget σ.1 := by exact_mod_cast left
    simp only [cons, ← sum_mul, ← sum_div]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (Real.exp_pos _)).2 ?_) (Real.exp_pos _).le
    exact sum_exp_score_le (fun _ => nonneg _ _) (fun _ => le_one _ _) pos (by linarith [room _ scores]) ht
  · have zero (y) : Y h ⟨σ, x, y⟩ = 0 := silent _ _ scores
    simp [cons, zero]

end OneKey
