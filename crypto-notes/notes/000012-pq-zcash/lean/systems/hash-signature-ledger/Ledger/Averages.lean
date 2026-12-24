import Ledger.LazyOracleTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.Nodup
/-! Averages, and probabilities cut at the counters. -/
namespace Hide
open Function
variable {τ : Type} [DecidableEq τ] {N : Nat}

theorem avg_mono {f g : Nat → ℚ} (h : ∀ v < N, f v ≤ g v) : avg N f ≤ avg N g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun v hv => h v (Finset.mem_range.1 hv)) (by positivity)
theorem avg_congr {f g : Nat → ℚ} (h : ∀ v < N, f v = g v) : avg N f = avg N g :=
  le_antisymm (avg_mono fun v hv => (h v hv).le) (avg_mono fun v hv => (h v hv).ge)
theorem avg_const (hN : 0 < N) (c : ℚ) : avg N (fun _ => c) = c := by
  have : (N : ℚ) ≠ 0 := by positivity
  simp [avg]; field_simp
theorem avg_add (f g : Nat → ℚ) : avg N (fun v => f v + g v) = avg N f + avg N g := by
  simp [avg, Finset.sum_add_distrib, add_div]
theorem avg_comm (f : Nat → Nat → ℚ) :
    avg N (fun u => avg N (f u)) = avg N (fun v => avg N (fun u => f u v)) := by
  simp only [avg, ← Finset.sum_div]; rw [Finset.sum_comm]
theorem avg_mem (s : Finset Nat) : avg N (fun v => if v ∈ s then 1 else 0) ≤ s.card / N := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_ite_mem]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card Finset.inter_subset_right

theorem pr_add (hN : 0 < N) (p : O τ) : ∀ T, pr N true p T + pr N false p T = 1 := by
  induction p with
  | ret a => intro T; cases a <;> simp [pr]
  | ask c k ih =>
    intro T; simp only [pr]; cases T c with
    | some v => exact ih v T
    | none => simp only [← avg_add, ih, avg_const hN]
  | coin k ih => intro T; simp only [pr, ← avg_add, ih, avg_const hN]
  | note q z k ih => exact ih
  | flag q z k ih => exact ih
theorem pr_nonneg (hN : 0 < N) (b) (p : O τ) : ∀ T, 0 ≤ pr N b p T := by
  induction p with
  | ret a => intro T; simp only [pr]; split <;> simp
  | ask c k ih =>
    intro T; simp only [pr]; cases T c with
    | some v => exact ih v T
    | none => rw [← avg_const hN 0]; exact avg_mono fun v _ => ih v _
  | coin k ih => intro T; simp only [pr]; rw [← avg_const hN 0]; exact avg_mono fun v _ => ih v _
  | note q z k ih => exact ih
  | flag q z k ih => exact ih

/-- As pr, but a run that passes a bound counts 0. -/
def prc (N Q Z : Nat) (b : Bool) : O τ → Table τ → ℚ
  | .ret a, _ => if a = b then 1 else 0
  | .ask c k, T => match T c with
    | some v => prc N Q Z b (k v) T
    | none => avg N fun v => prc N Q Z b (k v) (update T c (some v))
  | .coin k, T => avg N fun v => prc N Q Z b (k v) T
  | .note q z k, T => if q ≤ Q ∧ z ≤ Z then prc N Q Z b k T else 0
  | .flag _ _ k, T => prc N Q Z b k T
theorem prc_eq {Q Z b} (p : O τ) : ∀ T, Bounded N Q Z p T → prc N Q Z b p T = pr N b p T := by
  induction p with
  | ret a => intro T _; rfl
  | ask c k ih =>
    intro T; simp only [pr, prc, Bounded]; cases T c with
    | some v => exact ih v T
    | none => exact fun h => avg_congr fun v hv => ih v _ (h v hv)
  | coin k ih => exact fun T h => avg_congr fun v hv => ih v _ (h v hv)
  | note q z k ih => intro T h; simp only [prc, pr, h.1, h.2.1, and_self, ite_true]; exact ih T h.2.2
  | flag q z k ih => exact ih
theorem prc_le (hN : 0 < N) {Q Z b} (p : O τ) : ∀ T, prc N Q Z b p T ≤ 1 := by
  induction p with
  | ret a => intro T; simp only [prc]; split <;> simp
  | ask c k ih =>
    intro T; simp only [prc]; cases T c with
    | some v => exact ih v T
    | none => rw [← avg_const hN 1]; exact avg_mono fun v _ => ih v _
  | coin k ih => intro T; simp only [prc]; rw [← avg_const hN 1]; exact avg_mono fun v _ => ih v _
  | note q z k ih => intro T; simp only [prc]; split; exact ih T; simp
  | flag q z k ih => exact ih

section
variable {ι : Type} [DecidableEq ι]
/-- Average over uniform values for the names in a list. -/
def Ex (N : Nat) : List ι → ((ι → Nat) → ℚ) → ℚ
  | [], f => f fun _ => 0
  | x :: s, f => avg N fun v => Ex N s fun ω => f (update ω x v)
theorem Ex_mono (s : List ι) : ∀ {f g : (ι → Nat) → ℚ}, (∀ ω, f ω ≤ g ω) → Ex N s f ≤ Ex N s g := by
  induction s with
  | nil => exact fun h => h _
  | cons x s ih => exact fun h => avg_mono fun v _ => ih fun ω => h _
theorem Ex_const (hN : 0 < N) (s : List ι) (c : ℚ) : Ex N s (fun _ => c) = c := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [Ex, ih, avg_const hN]
theorem Ex_avg (s : List ι) : ∀ (f : Nat → (ι → Nat) → ℚ),
    Ex N s (fun ω => avg N fun v => f v ω) = avg N fun v => Ex N s (f v) := by
  induction s with
  | nil => intro f; rfl
  | cons x s ih =>
    intro f; simp only [Ex]
    rw [← avg_comm]; exact avg_congr fun u _ => ih fun v ω => f v (update ω x u)
theorem Ex_front (s : List ι) (i : ι) (hi : i ∈ s) : ∀ (f : (ι → Nat) → ℚ),
    Ex N s f = avg N fun v => Ex N (s.erase i) fun ω => f (update ω i v) := by
  induction s with
  | nil => simp at hi
  | cons x s ih =>
    intro f
    by_cases h : x = i
    · subst h; simp [Ex]
    · have hi' : i ∈ s := by simpa [Ne.symm h] using hi
      rw [List.erase_cons_tail (by simpa using h)]
      simp only [Ex]
      rw [← avg_comm]
      refine avg_congr fun u _ => ?_
      rw [ih hi']
      refine avg_congr fun v _ => ?_
      congr 1; funext ω; rw [update_comm h]
end
end Hide
