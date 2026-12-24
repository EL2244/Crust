import CollisionMemory.Clusters.Sensitivity
import CollisionMemory.Moments.Blocks
import CollisionMemory.Moments.Energy

/-!
# Repeated differences at one position (Lemma 10.6, Step 5)

Since a position takes the largest value that it sees, two differences at one position are, up to sign, the single difference
with the smaller value. So each block of labels counts only through its lowest value.
-/

noncomputable section
namespace CollisionMemory.Moments
open Finset Function Shared.Quantum
variable {X Y Γ E : Type} [Fintype X] [DecidableEq X] [LinearOrder Γ] [Fintype E]

/-- The difference of the weights at one position, when it sees the value `y`. For `y = ⊤` no difference is taken. -/
def jump (y : WithTop Γ) (u : Γ → Weight Y) (g : Γ) : Weight Y := WithTop.recTopCoe (u g) (fun y => u (max g y) - u g) y

theorem jump_jump (y' : WithTop Γ) (y : Γ) (u : Γ → Weight Y) (g : Γ) :
    ∃ s : ℂ, ‖s‖ ≤ 1 ∧ jump y' (jump (y : WithTop Γ) u) g = s • jump (min (y : WithTop Γ) y') u g := by
  induction y' using WithTop.recTopCoe with
  | top => exact ⟨1, norm_one.le, by rw [min_eq_left le_top, one_smul]; rfl⟩
  | coe y' =>
    refine ⟨-1, by simp, ?_⟩
    rw [← WithTop.coe_min, neg_one_smul]
    change u (max (max g y') y) - u (max g y') - (u (max g y) - u g) = -(u (max g (min y y')) - u g)
    rcases le_total y y' with h | h
    · rw [max_assoc, max_eq_left h, min_eq_left h]; abel
    · rw [max_assoc, max_eq_right h, min_eq_right h]; abel

omit [DecidableEq X] in
theorem normSq_product_le (Ψ : HistorySum X Y E) {φ φ' : X → Weight Y} (h : ∀ j, ∃ s : ℂ, ‖s‖ ≤ 1 ∧ φ j = s • φ' j) :
    normSq (Ψ (product φ)) ≤ normSq (Ψ (product φ')) := by
  choose s small eq using h
  rw [funext eq, normSq_product_smul]
  exact mul_le_of_le_one_left (normSq_nonneg _)
    (pow_le_one₀ (prod_nonneg fun _ _ => norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => small j))

/-- The lowest value in a block. -/
def lowest {ι : Type} (y : ι → Γ) (B : Finset ι) : WithTop Γ := B.inf fun i => (y i : WithTop Γ)

omit [Fintype X] in
theorem lowest_cons {k : ℕ} (y : Fin (k + 1) → Γ) (first : X) (J : Fin k → X) (j : X) :
    lowest y (block (Fin.cons first J : Fin (k + 1) → X) j) =
      if j = first then min (y 0 : WithTop Γ) (lowest (Fin.tail y) (block J j)) else lowest (Fin.tail y) (block J j) := by
  refine eq_of_forall_le_iff fun c => ?_
  by_cases h : j = first
  · simp only [ite_eq_left h, le_min_iff, lowest, Finset.le_inf_iff, block, mem_filter, mem_univ, true_and]
    rw [Fin.forall_fin_succ]
    simp [h, Fin.tail]
  · simp only [ite_eq_right h, lowest, Finset.le_inf_iff, block, mem_filter, mem_univ, true_and]
    rw [Fin.forall_fin_succ]
    simp [Ne.symm h, Fin.tail]

/-- `Σ_k` of a sum over histories, with one difference at each position of the tuple. -/
theorem sensitivity_le (Ψ : HistorySum X Y E) (k : ℕ) (y : Fin k → Γ) (u : X → Γ → Weight Y) (g : X → Γ) :
    sensitivity k y (fun g => Ψ (product fun j => u j (g j))) g ≤
      ∑ J : Fin k → X, normSq (Ψ (product fun j => jump (lowest y (block J j)) (u j) (g j))) := by
  induction k generalizing u with
  | zero =>
    have none (B : Finset (Fin 0)) : lowest y B = ⊤ := by rw [eq_empty_of_isEmpty B]; rfl
    simp only [none]
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    rw [sensitivity, ← (Fin.consEquiv fun _ : Fin (k + 1) => X).sum_comp, Fintype.sum_prod_type]
    refine sum_le_sum fun first _ => ?_
    let u' := update u first (jump (y 0 : WithTop Γ) (u first))
    have differ : difference first (y 0) (fun g => Ψ (product fun j => u j (g j))) =
        fun g => Ψ (product fun j => u' j (g j)) := funext fun g => by
      have only_first (φ : X → Weight Y) (h : ∀ j, j ≠ first → φ j = u j (g j)) :
          product φ = slot (fun j => u j (g j)) first (φ first) := by
        rw [← product_update]
        exact congrArg product (eq_update_iff.2 ⟨rfl, h⟩)
      rw [difference, only_first (fun j => u j (raise first (y 0) g j)) fun j ne => by rw [raise, update_of_ne ne],
        only_first (fun j => u j (g j)) fun _ _ => rfl,
        only_first (fun j => u' j (g j)) fun j ne => by simp only [u', update_of_ne ne], ← map_sub, ← map_sub]
      simp only [u', raise, update_self]
      rfl
    rw [differ]
    refine (ih _ u').trans (sum_le_sum fun J _ => normSq_product_le Ψ fun j => ?_)
    rw [show (Fin.consEquiv fun _ : Fin (k + 1) => X) (first, J) = (Fin.cons first J : Fin (k + 1) → X) from rfl, lowest_cons]
    split_ifs with h
    · simpa only [u', h, update_self] using jump_jump (lowest (Fin.tail y) (block J first)) (y 0) (u first) (g first)
    · exact ⟨1, norm_one.le, by simp only [u', update_of_ne h, one_smul]⟩

end CollisionMemory.Moments
