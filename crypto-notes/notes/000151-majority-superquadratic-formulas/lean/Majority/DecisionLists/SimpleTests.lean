import Majority.DecisionLists.NarrowTests

/-!
# Small tests add nothing to Φ

Lemma 12.3. By subadditivity, a decision list adds to Φ at most the sum of Φ over its tests. For tests in the class 𝒦,
the small terms of this sum can be replaced by a number that does not depend on how many there are.

Cut the list at the tests with Φ > θ. Each run between the cuts costs O(θ), so a test with Φ = φ > θ is charged
φ + O(θ), and the others are free. The paper then looks for a good threshold. We average over the thresholds
θ, 2θ, 4θ, …, with weights that decay so slowly that a test gains more from the thresholds above φ than it loses to
those below.
-/

namespace Majority
open Finset

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {t : α → BoolFn ι} {c : α → Bool} {l : List α} {θ : ℝ}

/-- Step 1: a run of small tests costs O(θ). -/
theorem Φ_decisionList_le_of_small (hθ : 0 ≤ θ) (small : ∀ a ∈ l, Simple (t a) ∧ Φ (t a) ≤ θ) (f : BoolFn ι) :
    Φ (decisionList t c l f) ≤ Φ f + 256 * θ := by
  have narrow (a) (ha : a ∈ l) : #(relevant (t a)) ≤ 4 * √θ := by
    have h := Real.le_sqrt_of_sq_le ((totalInfluence_sq_le_Φ _).trans (small a ha).2)
    linarith [(small a ha).1.card_relevant_le]
  have h (b) := Φ_decisionList_le_of_narrow c b (by positivity) narrow
  simp only [mul_pow, Real.sq_sqrt hθ] at h
  linarith [h false, h true, isMeasure_Φ.decisionList_le (t := t) (c := c) l f]

/-- Step 2: a bound for every threshold. -/
theorem Φ_decisionList_le_threshold (hθ : 0 ≤ θ) (simple : ∀ a ∈ l, Simple (t a)) (f : BoolFn ι) :
    Φ (decisionList t c l f) ≤ Φ f + ∑ₗ a ∈ l, (if θ < Φ (t a) then Φ (t a) + 256 * θ else 0) + 256 * θ := by
  suffices h : ∀ run, (∀ a ∈ run, Simple (t a) ∧ Φ (t a) ≤ θ) → Φ (decisionList t c run (decisionList t c l f)) ≤
      Φ f + ∑ₗ a ∈ l, (if θ < Φ (t a) then Φ (t a) + 256 * θ else 0) + 256 * θ from h [] (by simp)
  induction l with
  | nil => exact fun run small => by simpa [decisionList] using Φ_decisionList_le_of_small (c := c) hθ small f
  | cons a l ih =>
    intro run small
    replace ih := ih fun b hb => simple b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons]
    split_ifs with large
    · have rest : Φ (decisionList t c l f) ≤ _ := ih [] (by simp)
      have cut : Φ (decisionList t c (a :: l) f) ≤ _ := isMeasure_Φ.decisionList_le_sum (c := c) [a] (decisionList t c l f)
      simp only [List.map_singleton, List.sum_singleton] at cut
      linarith [Φ_decisionList_le_of_small (c := c) hθ small (decisionList t c (a :: l) f)]
    · have h := ih (run ++ [a]) (by have := simple a List.mem_cons_self; have := not_lt.1 large; grind)
      rwa [decisionList_append, ← zero_add (List.sum _)] at h

/-- Step 3: the average of the bounds for `n` successive thresholds, with weights in the ratio 513 / 514. -/
private theorem average_thresholds {X : ℝ} {φ : α → ℝ}
    (h : ∀ θ > 0, X ≤ ∑ₗ a ∈ l, (if θ < φ a then φ a + 256 * θ else 0) + 256 * θ) (n : ℕ) (hθ : 0 < θ) :
    (1 - (513 / 514) ^ n) * X ≤ ∑ₗ a ∈ l, (if θ < φ a then φ a - θ / 2 else 0) + (2 ^ n - 1) * θ / 2 := by
  induction n generalizing θ with
  | zero => simpa using List.sum_nonneg (List.forall_mem_map.2 fun a _ => by split_ifs <;> linarith)
  | succ n ih =>
    have tests : ∑ₗ a ∈ l, (1 / 514 * (if θ < φ a then φ a + 256 * θ else 0) +
        513 / 514 * if 2 * θ < φ a then φ a - 2 * θ / 2 else 0) ≤ ∑ₗ a ∈ l, if θ < φ a then φ a - θ / 2 else 0 :=
      List.sum_le_sum fun a _ => by split_ifs <;> linarith
    rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left] at tests
    have grows : θ ≤ 2 ^ n * θ := le_mul_of_one_le_left hθ.le (one_le_pow₀ one_le_two)
    rw [pow_succ, pow_succ]
    linarith [h θ hθ, ih (θ := 2 * θ) (by positivity)]

/-- The weights left after O(log (1/η)) thresholds are less than η. -/
private theorem exists_enough_thresholds {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {m : ℕ} (hm : 0 < m) :
    ∃ n : ℕ, (m / (m + 1) : ℝ) ^ n ≤ η ∧ 2 ^ n ≤ (2 / η) ^ m := by
  obtain ⟨k, below, above⟩ := exists_nat_pow_near ((one_le_inv₀ h0).2 h1) (one_lt_two (α := ℝ))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have halves : (m / (m + 1) : ℝ) ^ m ≤ 2⁻¹ := by
    have h := one_add_mul_le_pow (a := (m : ℝ)⁻¹) (by linarith [inv_pos.2 hm']) m
    rw [show (m / (m + 1) : ℝ) = (1 + (m : ℝ)⁻¹)⁻¹ by field_simp, inv_pow]
    exact inv_anti₀ two_pos (by rwa [mul_inv_cancel₀ hm'.ne', one_add_one_eq_two] at h)
  refine ⟨m * (k + 1), ?_, ?_⟩
  · calc _ ≤ (2⁻¹ : ℝ) ^ (k + 1) := by rw [pow_mul]; gcongr
      _ ≤ η := by rw [inv_pow]; exact inv_le_of_inv_le₀ h0 above.le
  · rw [pow_mul', pow_succ, div_eq_inv_mul]; gcongr

/-- Φ(f) if that exceeds θ, and otherwise 0. -/
noncomputable def Φover (θ : ℝ) (f : BoolFn ι) : ℝ := if θ < Φ f then Φ f else 0

theorem Φover_nonneg (θ : ℝ) (f : BoolFn ι) : 0 ≤ Φover θ f := by
  unfold Φover; split_ifs
  exacts [isMeasure_Φ.nonneg f, le_rfl]

/-- **Lemma 12.3,** in a linear form. -/
theorem Φ_decisionList_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (hθ : 0 < θ) (simple : ∀ a ∈ l, Simple (t a)) (f : BoolFn ι) :
    Φ (decisionList t c l f) ≤ Φ f + ((1 + 2 * η) * (∑ₗ a ∈ l, Φover θ (t a)) + (2 / η) ^ 513 * θ) := by
  obtain ⟨n, tail, size⟩ := exists_enough_thresholds h0 (by linarith) (m := 513) (by norm_num)
  generalize (2 / η) ^ 513 = B at size
  rw [show ((513 : ℕ) / ((513 : ℕ) + 1) : ℝ) = 513 / 514 by norm_num] at tail
  have average := average_thresholds (X := Φ (decisionList t c l f) - Φ f) (φ := fun a => Φ (t a)) (l := l)
    (fun θ hθ => by linarith [Φ_decisionList_le_threshold (c := c) hθ.le simple f]) n hθ
  have tests : ∑ₗ a ∈ l, (if θ < Φ (t a) then Φ (t a) - θ / 2 else 0) ≤ ∑ₗ a ∈ l, Φover θ (t a) :=
    List.sum_le_sum fun a _ => by unfold Φover; split_ifs <;> linarith
  have hT : 0 ≤ ∑ₗ a ∈ l, Φover θ (t a) := List.sum_nonneg (by simp [Φover_nonneg])
  have hB := mul_le_mul_of_nonneg_right size hθ.le
  have hB0 : 0 ≤ B * θ := le_trans (by positivity) hB
  rw [← sub_le_iff_le_add']
  generalize Φ (decisionList t c l f) - Φ f = X at *
  generalize ∑ₗ a ∈ l, Φover θ (t a) = T at *
  rcases le_total X 0 with hX | hX
  · exact hX.trans (by positivity)
  · have h : (1 - η) * X ≤ T + B * θ / 2 := by linarith [mul_le_mul_of_nonneg_right tail hX]
    nlinarith [mul_le_mul_of_nonneg_left h h0.le, mul_nonneg (mul_nonneg h0.le hX) (sub_nonneg.2 h1)]

end Majority
