import QuantumEvenMansour.Dependent.Compressed
import QuantumEvenMansour.Dependent.Setting
import QuantumEvenMansour.Embedding

/-! # From compressed states back to functions of the permutations

We apply `expand` to each amplitude of the attacker. Together with `Compressed` this gives Lemma 13.2. -/

noncomputable section
namespace QuantumEvenMansour.Dependent
open Finset Matrix Equiv Ties
open Fintype (card)
open scoped BigOperators
variable {ρ X ι κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype X] [DecidableEq X]

/-- The state of the attacker as a function of the permutations. -/
def expandState (h : Database ρ X → ι → ℝ) (P : ρ → Perm X) (i : ι) : ℝ := expand (h · i) P

theorem expandState_start (v : ι → ℝ) (P : ρ → Perm X) :
    expandState (fun I : Database ρ X => if I = fun _ => ∅ then v else 0) P = v := by
  funext i
  rw [expandState, expand, sum_eq_single_of_mem (fun _ => ∅) (mem_univ _) fun I _ ne => by simp [ne]]
  simp

omit [DecidableEq ρ] [Fintype X] in
theorem keep_start {good : Database ρ X → Prop} (empty : good fun _ => ∅) (v : ι → ℝ) :
    keep good (fun I => if I = fun _ => ∅ then v else 0) = fun I => if I = fun _ => ∅ then v else 0 := by
  funext I i
  by_cases h : I = fun _ => ∅ <;> simp [keep_apply, h, empty]

theorem expandState_control [Fintype ι] (M : Matrix κ ι ℝ) (h : Database ρ X → ι → ℝ) (P : ρ → Perm X) :
    expandState (control (fun _ => M) h) P = M *ᵥ expandState h P := by
  funext j
  simp only [expandState, expand, control, mulVec, dotProduct, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

section Errors
variable [Fintype ι] {s t w : ℕ} {h h' : Database ρ X → ι → ℝ} {φ : ι → X → ℝ}

/-- States that are close have expansions that are close. -/
theorem expandState_lipschitz (few : Few X t) (small : ∀ i I, h I i ≠ 0 → Bounded t I)
    (small' : ∀ i I, h' I i ≠ 0 → Bounded t I) :
    𝔼 P : ρ → Perm X, sqLen (expandState h P - expandState h' P) ≤ 8 ^ card ρ * sqDist h h' := by
  rw [expect_sqLen, show sqDist h h' = ∑ i, sqLen fun I => h I i - h' I i from sum_comm, mul_sum]
  refine sum_le_sum fun i _ => le_of_eq_of_le (expect_congr rfl fun P _ => ?_) (expand_bounded few fun I ne => ?_)
  · simp only [Pi.sub_apply, expandState, expand, sub_mul, sum_sub_distrib]
  · by_cases zero : h I i = 0
    exacts [small' i I fun zero' => ne (by simp [zero, zero']), small i I zero]

/-- A compressed query expands to almost an exact one. -/
theorem expandState_compressedQuery (few : Few X t) (small : ∀ i I, h I i ≠ 0 → Bounded t I) (x : ι → Point ρ X)
    (hφ : ∀ i y, |φ i y| ≤ 1) :
    𝔼 P : ρ → Perm X, sqLen (expandState (compressedQuery x φ h) P - query x φ (expandState h) P) ≤
      108 * 8 ^ card ρ / card X * ∑ I, sqLen (h I) := by
  rw [expect_sqLen, show ∑ I, sqLen (h I) = ∑ i, sqLen (h · i) from sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [Pi.sub_apply, expandState, query, compressedQuery_apply] using expand_query few (small i) (x i) (hφ i)

/-- If `h'` is close to the compressed query of `h`, then its expansion is close to the exact query. -/
theorem expandState_query (few : Few X (t + 2)) (small : ∀ i I, h I i ≠ 0 → Bounded t I)
    (small' : ∀ i I, h' I i ≠ 0 → Bounded (t + 2) I) (x : ι → Point ρ X) (hφ : ∀ i y, |φ i y| ≤ 1) :
    𝔼 P : ρ → Perm X, sqLen (expandState h' P - query x φ (expandState h) P) ≤
      2 * 8 ^ card ρ * (sqDist h' (compressedQuery x φ h) + 108 / card X * ∑ I, sqLen (h I)) := by
  have first := expandState_lipschitz (h' := compressedQuery x φ h) few small' fun i I ne => by
    rw [compressedQuery_apply] at ne
    exact bounded_compress (x i) (fun I ne => bounded_compress (x i) (small i) I (right_ne_zero_of_mul ne)) I ne
  have second := expandState_compressedQuery (few.mono (t.le_add_right 2)) small x hφ
  calc _ ≤ 2 * 𝔼 P : ρ → Perm X, sqLen (expandState h' P - expandState (compressedQuery x φ h) P) +
        2 * 𝔼 P : ρ → Perm X, sqLen (expandState (compressedQuery x φ h) P - query x φ (expandState h) P) := by
        simp only [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, ← add_div]
        exact div_le_div_of_nonneg_right (sqDist_le _ _ _) (Nat.cast_nonneg _)
    _ ≤ _ := by linear_combination 2 * first + 2 * second

/-- If the bad keys are discarded before and after the query, both terms of that bound are O(η). -/
theorem Setting.expect_errors_le {Key σ : Type} [AddCommGroup X] [Fintype Key] [Nonempty Key] {η : ℝ} {round : σ → ℕ → ρ}
    {key : σ → Key → ℕ → X} {good : Key → Database ρ X → Prop} (setting : Setting w round key t η good)
    (reach : Reachable s h) (lt : s < t) (x : ι → Point ρ X) (hφ : ∀ i y, |φ i y| ≤ 1) :
    𝔼 K : Key, (sqDist (keep (good K) (compressedQuery x φ h)) (compressedQuery x φ (keep (good K) h)) +
      108 / card X * ∑ I, sqLen (keep (good K) h I)) ≤ 112 * η := by
  have discarding := commutes_compressedQuery setting.rule reach lt x hφ
  have compressing : 𝔼 K : Key, 108 / (card X : ℝ) * ∑ I, sqLen (keep (good K) h I) ≤ 108 * (1 / card X) :=
    expect_le univ_nonempty fun K _ =>
      (mul_le_of_le_one_right (by positivity) (reachable_keep (good K) reach).sum_sqLen_le).trans_eq (by ring)
  rw [expect_add_distrib]
  linarith [setting.inv_le]

end Errors

/-- The state does not depend on the key, so the key can be drawn after the database. -/
theorem draw_key_last {α Key : Type} [Fintype α] [Fintype Key] [Nonempty Key] {g : α → ℝ} {good : Key → α → Prop}
    {cost : Key → α → ℝ} {B : ℝ} (h : ∀ I, g I ≠ 0 → 𝔼 K : Key, ind (good K I) * cost K I ≤ B) :
    𝔼 K : Key, ∑ I, (ind (good K I) * g I) ^ 2 * cost K I ≤ sqLen g * B := by
  rw [expect_sum_comm, sqLen, sum_mul]
  refine sum_le_sum fun I _ => ?_
  by_cases zero : g I = 0
  · simp [zero]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (h I zero) (sq_nonneg _))
  rw [mul_expect]
  exact expect_congr rfl fun K _ => by rw [ind_mul_sq]; ring

omit [Fintype X] [DecidableEq X] in
theorem long_congr [AddCommGroup X] {w : ℕ} {I I' : ℕ → Table X} {k k' : ℕ → X} {x : Point ℕ X} (h : Long w I k x)
    (same : ∀ i < w, I i = I' i ∧ k i = k' i) : Long w I' k' x := by
  obtain ⟨lt, z, passes, chain⟩ := h
  exact ⟨lt, z, by rwa [← (same _ lt).2], fun i hi => by rw [← (same i hi).1, ← (same i hi).2]; exact chain i hi⟩

end QuantumEvenMansour.Dependent
