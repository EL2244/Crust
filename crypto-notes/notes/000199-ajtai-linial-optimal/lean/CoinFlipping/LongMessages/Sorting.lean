import CoinFlipping.Fibers

/-!
# Sorting makes a function monotone and helps no coalition (Lemma 9.2, second half)

We sort the values of the function on every line in direction `i`, for one `i` after another. This is the shifting
argument of Ben-Or and Linial.
-/

namespace CoinFlipping

open Finset Function

variable {n m : ℕ}

namespace Sorting

variable (i : Fin n) (f : (Fin n → Fin (m + 1)) → Bool)

/-- How often `f` takes the value `b` on the line through `x` in direction `i`. -/
def count (b : Bool) (x : Fin n → Fin (m + 1)) : ℕ := #{a | f (update x i a) = b}

/-- The function with its values sorted on every line in direction `i`. -/
def sorted (x : Fin n → Fin (m + 1)) : Bool := count i f false x ≤ x i

theorem count_add_count (x : Fin n → Fin (m + 1)) : count i f false x + count i f true x = m + 1 := by
  simpa [count] using card_filter_add_card_filter_not (s := univ) fun a => f (update x i a) = false

theorem sorted_update (x : Fin n → Fin (m + 1)) (a : Fin (m + 1)) :
    sorted i f (update x i a) = decide (count i f false x ≤ a) := by
  have : count i f false (update x i a) = count i f false x := by simp [count]
  rw [sorted, this, update_self]

theorem count_sorted (b : Bool) (x : Fin n → Fin (m + 1)) : count i (sorted i f) b x = count i f b x := by
  have total := count_add_count i f x
  have zeros : count i (sorted i f) false x = count i f false x := by
    rw [count]
    simp only [sorted_update, decide_eq_false_iff_not, not_le, Fin.card_filter_val_lt]
    omega
  have := count_add_count i (sorted i f) x
  cases b <;> omega

variable {i f}

/-- On sorted lines, the sets where the value is `b` are nested. -/
theorem sorted_nested {b : Bool} {x y : Fin n → Fin (m + 1)} (h : count i f b x ≤ count i f b y) {a : Fin (m + 1)} :
    sorted i f (update x i a) = b → sorted i f (update y i a) = b := by
  have := count_add_count i f x
  have := count_add_count i f y
  cases b <;> simp only [sorted_update, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

theorem update_mem_fiber {Q : Finset (Fin n)} {x y : Fin n → Fin (m + 1)} (h : y ∈ fiber (insert i Q) x)
    (a : Fin (m + 1)) : update y i a ∈ fiber Q (update x i a) := fun j hj => by
  by_cases e : j = i
  · simp [e]
  · simpa [e] using h j (by simp [e, hj])

/-- The points of a line at which others can force `b` form a union, with one set for each of their choices. -/
theorem canForce_update {Q : Finset (Fin n)} (hi : i ∉ Q) {b : Bool} {x : Fin n → Fin (m + 1)} {a : Fin (m + 1)} :
    CanForce Q f b (update x i a) ↔ ∃ y : fiber (insert i Q) x, f (update y.1 i a) = b := by
  refine ⟨fun ⟨y, hy, hb⟩ => ⟨⟨y, ?_⟩, ?_⟩, fun ⟨y, hb⟩ => ⟨_, update_mem_fiber y.2 a, hb⟩⟩
  · rw [insert_eq, mem_fiber_union]
    exact ⟨_, mem_fiber_singleton.2 ⟨a, rfl⟩, hy⟩
  · obtain rfl : y i = a := by simpa using hy i hi
    simpa using hb

/-- No coalition gains from the sorting. -/
theorem pr_canForce_sorted_le (Q : Finset (Fin n)) (b : Bool) :
    (unif _).pr (CanForce Q (sorted i f) b) ≤ (unif _).pr (CanForce Q f b) := by
  by_cases hi : i ∈ Q
  · -- A line has the same values as before.
    refine Law.pr_mono _ fun x ⟨y, hy, hb⟩ => ?_
    have : 0 < count i (sorted i f) b y := card_pos.2 ⟨y i, by simpa using hb⟩
    obtain ⟨a, ha⟩ := card_pos.1 (this.trans_eq (count_sorted i f b y))
    exact ⟨_, fiber_trans (fiber_mono (singleton_subset_iff.2 hi) (mem_fiber_singleton.2 ⟨a, rfl⟩)) hy,
      (mem_filter.1 ha).2⟩
  · -- A union of nested sets is no larger than the largest of them.
    rw [unif_fun, Law.pr_pi_update _ i, Law.pr_pi_update _ i (CanForce Q f b)]
    refine Law.ex_mono _ fun x => ?_
    have : Nonempty (fiber (insert i Q) x) := ⟨x, self_mem_fiber _ x⟩
    obtain ⟨y, largest⟩ := Finite.exists_max fun y : fiber (insert i Q) x => count i f b y
    simp only [canForce_update hi]
    calc _ ≤ (unif _).pr fun a => sorted i f (update y.1 i a) = b :=
          Law.pr_mono _ fun a ⟨z, hz⟩ => sorted_nested (largest z) hz
      _ = (unif _).pr fun a => f (update y.1 i a) = b := by
          rw [pr_unif, pr_unif]
          exact congrArg (fun k : ℕ => (k : ℝ) / _) (count_sorted i f b y)
      _ ≤ _ := Law.pr_mono _ fun a h => ⟨y, h⟩

/-- `f` is monotone in the coordinates of `S`. -/
def MonotoneIn (S : Finset (Fin n)) (f : (Fin n → Fin (m + 1)) → Bool) : Prop :=
  ∀ x, ∀ y ∈ fiber S x, x ≤ y → f y = false → f x = false

/-- Sorting in a new direction preserves monotonicity in the old ones. -/
theorem MonotoneIn.sorted {S : Finset (Fin n)} (h : MonotoneIn S f) : MonotoneIn (insert i S) (sorted i f) := by
  intro x y hy le
  have fewer : count i f false y ≤ count i f false x := card_le_card fun a ha => mem_filter.2 ⟨mem_univ a,
    h _ _ (update_mem_fiber hy a) (update_le_update_iff.2 ⟨le_rfl, fun j _ => le j⟩) (mem_filter.1 ha).2⟩
  have : (x i : ℕ) ≤ y i := le i
  simp only [Sorting.sorted, decide_eq_false_iff_not]
  omega

end Sorting

/-- The second half of **Lemma 9.2**. Every function on a grid can be replaced by a monotone one, on which no coalition
does better. -/
theorem exists_monotone (f : (Fin n → Fin (m + 1)) → Bool) : ∃ g : (Fin n → Fin (m + 1)) → Bool, Monotone g ∧
    ∀ Q b, (unif _).pr (CanForce Q g b) ≤ (unif _).pr (CanForce Q f b) := by
  have sort (S : Finset (Fin n)) : ∃ g : (Fin n → Fin (m + 1)) → Bool, Sorting.MonotoneIn S g ∧
      ∀ Q b, (unif _).pr (CanForce Q g b) ≤ (unif _).pr (CanForce Q f b) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, fun x y hy _ h => mem_fiber_empty.1 hy ▸ h, fun _ _ => le_rfl⟩
    | insert i S _ ih =>
      obtain ⟨g, monotone, le⟩ := ih
      exact ⟨_, monotone.sorted, fun Q b => (Sorting.pr_canForce_sorted_le Q b).trans (le Q b)⟩
  obtain ⟨g, monotone, le⟩ := sort univ
  refine ⟨g, fun x y h => ?_, le⟩
  cases hy : g y
  exacts [(monotone x y mem_fiber_univ h hy).le, Bool.le_true _]

end CoinFlipping
