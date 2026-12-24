import Vrf.Math.Database.Proof.Stop
import Quantum.Proof.WalkTreeTieLazy
/-! # Values drawn as they are read, against one uniform function on the cells -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Function Finset
open scoped ENNReal
variable {X Y K B σ ι α C : Type} [Fintype Y] [Nonempty Y] [Fintype C] (Γ : Game X Y K B σ ι) (e : C ↪ X) {F : Finset X}

/-- The game on the fixed function g. -/
def still (g : X → Y) : (c : Call X K) → σ × Entries X Y → PMF (c.Reply Y B × σ × Entries X Y)
  | .ask x, u => .pure (g x, u)
  | .look x, u => .pure (g x, u.1, insert (x, g x) u.2)
  | .step k, u => (Γ.draw u.1 k).map fun b => (b, Γ.next u.1 k b, u.2)
/-- The values that the table T and the function u on the cells give. -/
def full (T : X → Option Y) (u : C → Y) (x : X) : Y := (T x).getD (extend e u (fun _ => Classical.arbitrary Y) x)
omit [Fintype Y] [Fintype C] in
theorem full_none {T : X → Option Y} {j : C} (h : T (e j) = none) (u : C → Y) : full e T u (e j) = u j := by
  simp [full, h, e.injective.extend_apply]
/-- A fresh value of the cell j, drawn or read from u. -/
theorem fresh_cell {T : X → Option Y} {j : C} (h : T (e j) = none) (M : Y → (X → Y) → ℝ≥0∞) :
    ∑' y, unif Y y * ∑ u, M y (full e (update T (e j) (some y)) u) = ∑ u, M (u j) (full e T u) := by
  have key := Common.Walk.Tie.sum_swap_cell j (fun v u => M v (full e (update T (e j) (some v)) u)) fun v u w => by
    congr 1
    funext x
    by_cases c : x = e j
    · simp [full, c]
    · simp only [full, update_of_ne c]
      congr 1
      by_cases m : ∃ i, e i = x
      · obtain ⟨i, rfl⟩ := m
        rw [e.injective.extend_apply, e.injective.extend_apply, update_of_ne fun a => c (congrArg e a)]
      · rw [extend_apply' _ _ _ m, extend_apply' _ _ _ m]
  simp only [tsum_fintype, PMF.uniformOfFintype_apply]
  rw [← mul_sum, key, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  refine sum_congr rfl fun u _ => congrArg _ (funext fun x => ?_)
  by_cases c : x = e j
  · rw [c, full_none e h]; simp [full]
  · simp [full, update_of_ne c]
theorem lazy_whole (hF : ∀ x ∈ F, ∃ j, e j = x) (φ : α × σ × Entries X Y → ℝ≥0∞) (p : Prog (Call X K) (Call.Reply Y B) α)
    (hp : Inside F p) (T : X → Option Y) (s : σ) (D : Entries X Y) :
    Fintype.card (C → Y) * mean (seen Γ) p (T, s, D) (fun r => φ (r.1, r.2.2)) = ∑ u, mean (still Γ (full e T u)) p (s, D) φ := by
  induction p generalizing T s D with
  | ret a => simp
  | draw p k ih =>
    simp only [mean_draw]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ← ENNReal.tsum_mul_left]
    exact tsum_congr fun b => by rw [← mul_sum, ← ih b (hp b) T s D, mul_left_comm]
  | ask c k ih =>
    cases c with
    | ask x =>
      obtain ⟨j, rfl⟩ := hF x hp.1
      simp only [mean_ask (still Γ _), still, tsum_pure_mul']
      cases h : T (e j) with
      | some y => rw [ask_some Γ s D _ h, ih y (hp.2 y)]; simp only [full, h, Option.getD_some]
      | none =>
        rw [ask_none Γ s D _ h, ← ENNReal.tsum_mul_left]
        simp only [mul_left_comm (Fintype.card (C → Y) : ℝ≥0∞), fun y => ih y (hp.2 y), full_none e h]
        exact fresh_cell e h fun y g => mean (still Γ g) (k y) (s, D) φ
    | look x =>
      obtain ⟨j, rfl⟩ := hF x hp.1
      simp only [mean_ask (still Γ _), still, tsum_pure_mul']
      cases h : T (e j) with
      | some y => rw [look_some Γ s D _ h, ih y (hp.2 y)]; simp only [full, h, Option.getD_some]
      | none =>
        rw [look_none Γ s D _ h, ← ENNReal.tsum_mul_left]
        simp only [mul_left_comm (Fintype.card (C → Y) : ℝ≥0∞), fun y => ih y (hp.2 y), full_none e h]
        exact fresh_cell e h fun y g => mean (still Γ g) (k y) (s, insert (e j, y) D) φ
    | step c =>
      simp only [mean_ask (still Γ _), still, tsum_map_mul', step_mean]
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ← ENNReal.tsum_mul_left]
      exact tsum_congr fun b => by rw [← mul_sum, ← ih b (hp.2 b) T _ D, mul_left_comm]
end Vrf.Database
