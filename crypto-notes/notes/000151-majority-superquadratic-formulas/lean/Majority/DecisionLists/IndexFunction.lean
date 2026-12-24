import Majority.DecisionLists.Basic
import Shared.Probability.Concentration.Jensen

/-!
# The index function of a list of tests

The index function σ says which test is the first to fire. It takes at least as many values as there are live tests. The
functions c ∘ σ are the decision lists with these tests, for the various outputs c. Their influence is governed by the
sensitivity of the one test that fires. So it is bounded by the ℓ⁴ norm of the sensitivities of the tests, which for
many tiny tests is much less than their sum.
-/

namespace Majority.TinyTests
open Complexity Finset

variable {ι α : Type} {t : α → BoolFn ι}

/-- **Definition 12.1.** The position of the first test that fires. The last value says that none does. -/
def index (t : α → BoolFn ι) (l : List α) (x : ι → Bool) : Fin (l.length + 1) :=
  ⟨l.findIdx (t · x), Nat.lt_succ_of_le List.findIdx_le_length⟩

theorem index_cons (a : α) (l : List α) (x : ι → Bool) : index t (a :: l) x = if t a x then 0 else (index t l x).succ := by
  cases h : t a x <;> simp [index, List.findIdx_cons, h]

theorem live_append_le (l l' : List α) : live t (l ++ l') ≤ live t l + live t l' := by
  suffices ∀ A, liveOn t (l ++ l') A ≤ liveOn t l A + live t l' from this _
  induction l with
  | nil => exact fun A => (liveOn_mono l' fun _ _ => trivial).trans (Nat.le_add_left _ _)
  | cons a l ih => exact fun A => (Nat.add_le_add_left (ih _) _).trans (Nat.add_assoc _ _ _).ge

/-! ## Live tests are values of the index function -/

private theorem liveOn_le_card (l : List α) {A : (ι → Bool) → Prop} {V : Finset (Fin (l.length + 1))}
    (h : ∀ x, A x → index t l x ∈ V) : liveOn t l A ≤ #V := by
  induction l generalizing A with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have split : #V = (if 0 ∈ V then 1 else 0) + #{j : Fin (l.length + 1) | j.succ ∈ V} := by
      rw [card_filter]
      exact Eq.trans (by simp) (Fin.sum_univ_succ fun j => if j ∈ V then 1 else 0)
    rw [split]
    refine Nat.add_le_add ?_ (ih fun x hx => by simpa [index_cons, hx.2] using h x hx.1)
    split
    · obtain ⟨-, x, hx, fires⟩ := ‹_ ∧ _›
      rw [ite_eq_left (by simpa [index_cons, fires] using h x hx)]
    · exact Nat.zero_le _

theorem live_eq_zero {l : List α} (const : ∀ x y, index t l x = index t l y) : live t l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have first : IsConstant (t a) := fun x y => by
      have := congrArg Fin.val (const x y)
      cases hx : t a x <;> cases hy : t a y <;> simp [index_cons, hx, hy] at this ⊢
    rw [live, liveOn, ite_eq_right (·.1 first), zero_add, ← Nat.le_zero]
    obtain ⟨_ | _, e⟩ := first.exists_eq
    · exact (liveOn_mono l fun _ _ => trivial).trans (ih fun x y => by simpa [index_cons, e] using const x y).le
    · exact liveOn_le_card (V := ∅) l (by simp [e])

variable [Fintype ι] [DecidableEq ι]

theorem live_le_card_image (l : List α) : live t l ≤ #(univ.image (index t l)) :=
  liveOn_le_card l fun x _ => mem_image_of_mem _ (mem_univ x)

/-! ## Functions of the index -/

theorem L_comp_index_le (l : List α) (c : Fin (l.length + 1) → Bool) : (L fun x => c (index t l x) : ℝ) ≤ ∑ₗ a ∈ l, L (t a) := by
  induction l with
  | nil => exact (isMeasure_L.const (c 0)).le
  | cons a l ih =>
    have e : (fun x => c (index t (a :: l) x)) = decisionList t (fun _ => c 0) [a] fun x => c (index t l x).succ :=
      funext fun x => by rw [index_cons, apply_ite c]; rfl
    rw [e]
    refine (isMeasure_L.decisionList_le_sum _ _).trans ?_
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    linarith [ih fun j => c j.succ]

/-- A flip that raises the index switches off the test that fired. -/
private theorem card_raising_pow_le (l : List α) (x : ι → Bool) :
    (#{i | index t l x < index t l (flipAt i x)} : ℝ) ^ 4 ≤ ∑ₗ a ∈ l, (sensitivity (t a) x : ℝ) ^ 4 := by
  have mono {S T : Finset ι} (h : S ⊆ T) : (#S : ℝ) ^ 4 ≤ #T ^ 4 := by gcongr
  induction l with
  | nil => simp [index]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    cases hx : t a x
    · refine le_add_of_nonneg_of_le (by positivity) ((mono fun i => ?_).trans ih)
      cases hy : t a (flipAt i x) <;> simp [index_cons, hx, hy]
    · refine le_add_of_le_of_nonneg (mono fun i => ?_) (List.sum_nonneg (by simp))
      cases hy : t a (flipAt i x) <;> simp [index_cons, hx, hy]

/-- As in (12.1), we count each sensitive edge at the end with the smaller index. Then we use Jensen's inequality. -/
theorem totalInfluence_comp_index_le (l : List α) (c : Fin (l.length + 1) → Bool) :
    (totalInfluence fun x => c (index t l x)) ^ 4 ≤
      2 ^ 4 * ∑ₗ a ∈ l, (unif (ι → Bool)).ex fun x => (sensitivity (t a) x : ℝ) ^ 4 := by
  have edges : (totalInfluence fun x => c (index t l x)) ≤
      2 * (unif (ι → Bool)).ex fun x => #{i | index t l x < index t l (flipAt i x)} := by
    simp only [totalInfluence, sensitivity_eq_sum, ← sum_boole, Law.ex_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [two_mul]
    conv_rhs => enter [2]; rw [← ex_flipAt i]
    rw [← Law.ex_add]
    refine Law.ex_mono _ fun x => ?_
    simp only [flipAt_flipAt]
    obtain h | h | h := lt_trichotomy (index t l x) (index t l (flipAt i x))
    · rw [ite_eq_left h]; split_ifs <;> norm_num
    · simp [h]
    · rw [ite_eq_left h]; split_ifs <;> norm_num
  refine (pow_le_pow_left₀ (totalInfluence_nonneg _) edges 4).trans ?_
  rw [mul_pow, ← ex_listSum]
  exact mul_le_mul_of_nonneg_left
    ((Law.jensen_pow _ (fun _ _ => Nat.cast_nonneg _) 4).trans (Law.ex_mono _ (card_raising_pow_le l))) (by norm_num)

end Majority.TinyTests
