import NearLinearGoldreich.Parities.Chance
import NearLinearGoldreich.Update

/-! # From a distinguisher to a predictor (Step 1 of Lemma 7.1)

A secret x gives every tuple a the label `f x a`. If no circuit can predict the label of a fresh tuple from noisy labels of
other tuples, then the noisy labels look uniform. This is the hybrid argument, in the form that a test hardly notices
when one label is flipped. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Recovery
open Finset Function Pke
open Pke.F2 (sign)

variable {X T I N : Type} [Finite X] [Nonempty X] [Finite T] [Nonempty T] [Fintype I] [DecidableEq I] [Finite N] [Nonempty N]
  (f : X → T → F2) (e : N → F2)

/-- Uniform tuples and their noisy labels. -/
def samples (ω : (I → N) × X × (I → T)) : (I → T) × (I → F2) := (ω.2.2, fun α => f ω.2.1 (ω.2.2 α) + e (ω.1 α))

/-- How well A predicts the label of a fresh tuple, from tuples whose labels carry noise drawn from μ. -/
def correlation (μ : Law (I → F2)) (A : (I → T) × (I → F2) × T → F2) : ℝ :=
  μ.ex fun n => (unif (X × (I → T) × T)).ex fun ω => sign (A (ω.2.1, (fun α => f ω.1 (ω.2.1 α) + n α), ω.2.2) + f ω.1 ω.2.2)

/-- The predictor that runs the test D with the fresh tuple and the label b in place of sample j. -/
def predictor (D : (I → T) × (I → F2) → F2) (j : I) (b : F2) (p : (I → T) × (I → F2) × T) : F2 :=
  D (update p.1 j p.2.2, update p.2.1 j b)

theorem correlation_predictor (D : (I → T) × (I → F2) → F2) (j : I) (b : F2) :
    ((law (samples f e)).ex fun s => sign (s.2 j) * sign (D (s.1, update s.2 j b))) =
      bias e * correlation f (noiseString I e) (predictor D j b) := by
  let G (c : I → N) (ω : X × (I → T)) : ℝ := sign (D (ω.2, update (fun α => f ω.1 (ω.2 α) + e (c α)) j b) + f ω.1 (ω.2 j))
  have tuple : correlation f (noiseString I e) (predictor D j b) = (unif (I → N)).ex fun c => (unif _).ex (G c) := by
    refine ex_congr (unif (I → N)) fun c => ?_
    show (unif (X × (I → T) × T)).ex _ = _
    rw [ex_unif_pair, ex_unif_pair (G c)]
    refine ex_congr _ fun x => ?_
    rw [ex_unif_pair, ex_update j fun W => G c (x, W)]
    refine ex_congr _ fun W => ex_congr _ fun a => ?_
    simp only [G, predictor, update_self]
    rw [(update_eq_update (i := j) (c := b) (y := fun α => f x (update W j a α) + e (c α)) (y' := fun α => f x (W α) + e (c α))).2
      fun α ne => by rw [update_of_ne ne]]
  rw [tuple, ← Law.ex_const_mul]
  show (unif ((I → N) × X × (I → T))).ex (fun ω => sign ((samples f e ω).2 j) * sign (D (ω.2.2, update (samples f e ω).2 j b))) = _
  rw [ex_unif_pair, ex_update j]
  refine ex_congr _ fun c => ?_
  rw [mul_comm, bias, ← Law.ex_const_mul]
  refine ex_congr _ fun c' => ?_
  rw [mul_comm, ← Law.ex_const_mul]
  refine ex_congr _ fun ω => ?_
  simp only [samples, G, update_self, F2.sign_add]
  rw [(update_eq_update (i := j) (c := b) (y := fun α => f ω.1 (ω.2 α) + e (update c j c' α)) (y' := fun α => f ω.1 (ω.2 α) + e (c α))).2
    fun α ne => by rw [update_of_ne ne]]
  ring

/-- If the two predictors fail, then D does not notice that label j is flipped. -/
theorem flip_one_label (D : (I → T) × (I → F2) → F2) (j : I) {δ : ℝ} (h : ∀ b, |correlation f (noiseString I e) (predictor D j b)| ≤ δ) :
    |((law (samples f e)).ex fun s => sign (D s)) - (law (samples f e)).ex fun s => sign (D (s.1, update s.2 j (s.2 j + 1)))| ≤ 2 * δ := by
  have split (s : (I → T) × (I → F2)) : sign (D s) - sign (D (s.1, update s.2 j (s.2 j + 1))) =
      sign (s.2 j) * sign (D (s.1, update s.2 j 0)) - sign (s.2 j) * sign (D (s.1, update s.2 j 1)) := by
    rw [show D s = D (s.1, update s.2 j (s.2 j)) by rw [update_eq_self]]
    rcases F2.eq_zero_or_one (s.2 j) with h | h <;> rw [h]
    · rw [F2.sign_zero, zero_add]; ring
    · rw [F2.sign_one, CharTwo.add_self_eq_zero]; ring
  rw [← Law.ex_sub, ex_congr _ split, Law.ex_sub, correlation_predictor, correlation_predictor, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_bias_le e)).trans ((abs_sub _ _).trans (by linarith [h 0, h 1]))

/-- Unpredictable labels look uniform. -/
theorem pseudorandom_of_unpredictable [Bits T] {S : ℕ} {δ : ℝ} (δ0 : 0 ≤ δ)
    (h : ∀ A, HasCirc A (S + Fintype.card I) → |correlation f (noiseString I e) A| ≤ δ) :
    Pseudorandom S (Fintype.card I * δ) (samples (I := I) f e) := by
  intro D hD
  let shifted (u : I → F2) : ℝ := (law (samples f e)).ex fun s => sign (D (s.1, s.2 + u))
  have flips (U : Finset I) : |shifted 0 - shifted fun α => if α ∈ U then 1 else 0| ≤ #U * (2 * δ) := by
    induction U using Finset.induction_on with
    | empty => simp [Pi.zero_def]
    | insert j U hj ih =>
      obtain ⟨u, hu⟩ : ∃ u : I → F2, u = fun α => if α ∈ U then 1 else 0 := ⟨_, rfl⟩
      have shift : HasCirc (fun s : (I → T) × (I → F2) => D (s.1, s.2 + u)) (S + Fintype.card I) :=
        (hD.comp ((IsProj.hasCirc (s := 0) (by fun_prop)).prodMk ((IsProj.hasCirc (s := 0) (f := fun s : (I → T) × (I → F2) => s.2)
          (by fun_prop)).add ((IsProj.const u).hasCirc (s := 0))))).mono (by simp)
      have step := flip_one_label f e (fun s => D (s.1, s.2 + u)) j fun b =>
        h _ (shift.comp_proj (f := fun p : (I → T) × (I → F2) × T => (update p.1 j p.2.2, update p.2.1 j b)) (by fun_prop))
      have more (y : I → F2) : update y j (y j + 1) + u = y + fun α => if α ∈ insert j U then 1 else 0 := by
        funext α
        by_cases same : α = j <;> simp [hu, same, hj]
      simp only [more] at step
      rw [← hu] at ih
      rw [card_insert_of_notMem hj, Nat.cast_succ, add_one_mul]
      exact (abs_sub_le _ _ _).trans (add_le_add ih step)
  have any (u : I → F2) : |shifted 0 - shifted u| ≤ Fintype.card I * (2 * δ) := by
    have := flips {α | u α = 1}
    simp only [mem_filter_univ, ← F2.eq_ite] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (by linarith))
  have uniform : (unif (I → F2)).ex shifted = (unif _).ex fun s => sign (D s) := by
    rw [Law.ex_comm, ex_congr _ fun s : (I → T) × (I → F2) => ex_of_law (law_add_left s.2) fun y => sign (D (s.1, y)), ex_unif_pair]
    exact ex_of_law (e := fun ω : (I → N) × X × (I → T) => ω.2.2) ((law_snd Prod.snd).trans (law_snd id))
      fun W => (unif (I → F2)).ex fun y => sign (D (W, y))
  have close := (unif (I → F2)).abs_ex_sub_le_const any
  rw [uniform, Law.ex_const] at close
  simp only [shifted, add_zero, Law.ex_sign] at close
  obtain ⟨a, b⟩ := abs_le.1 close
  exact abs_le.2 ⟨by linarith, by linarith⟩

end NearLinearGoldreich.Recovery
