import Majority.DecisionLists.Basic

/-!
# Only the live tests matter
-/

namespace Majority

variable {ι α : Type} {t : α → BoolFn ι} {c : α → Bool}

/-- If no test is live, then the first one always fires or never does. -/
theorem of_live_cons_eq_zero {a : α} {l : List α} (h : live t (a :: l) = 0) :
    (∀ x, t a x = true) ∨ (∀ x, t a x = false) ∧ live t l = 0 := by
  rw [live, liveOn, Nat.add_eq_zero_iff] at h
  by_cases never : ∀ x, t a x = false
  · exact .inr ⟨never, by simpa [never, live] using h.2⟩
  · obtain ⟨x, hx⟩ : ∃ x, t a x = true := by simpa using never
    have constant : IsConstant (t a) := by_contra fun e => absurd h.1 (by rw [ite_eq_left ⟨e, x, trivial, hx⟩]; decide)
    exact .inl fun y => (constant y x).trans hx

/-- A test that is live in a list is live in every sublist that contains it. The other tests are counted by `φ`. -/
theorem live_le_live_filter (P : α → Prop) [DecidablePred P] {l : List α} {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a)
    (h1 : ∀ a ∈ l, ¬P a → ¬IsConstant (t a) → 1 ≤ φ a) : (live t l : ℝ) ≤ live t (l.filter P) + ∑ₗ a ∈ l, φ a := by
  unfold live
  generalize (fun _ => True : (ι → Bool) → Prop) = A
  induction l generalizing A with
  | nil => simp
  | cons a l ih =>
    have rest := ih (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) fun x => A x ∧ t a x = false
    by_cases h : P a
    · rw [List.filter_cons_of_pos (by simpa using h), liveOn, liveOn, List.map_cons, List.sum_cons]
      push_cast
      linarith [h0 a]
    · have fewer : (liveOn t (l.filter P) (fun x => A x ∧ t a x = false) : ℝ) ≤ liveOn t (l.filter P) A :=
        Nat.cast_le.2 (liveOn_mono _ fun _ => And.left)
      rw [List.filter_cons_of_neg (by simpa using h), liveOn, List.map_cons, List.sum_cons]
      split_ifs with alive <;> push_cast
      · linarith [h1 a List.mem_cons_self h alive.1]
      · linarith [h0 a]

/-- If each test has measure at most `k`, then the list costs at most `k` for each live test. -/
theorem IsMeasure.decisionList_le_live {μ : BoolFn ι → ℝ} (hμ : IsMeasure μ) {k : ℝ} {l : List α}
    (hk : ∀ a ∈ l, μ (t a) ≤ k) (f : BoolFn ι) : μ (decisionList t c l f) ≤ μ f + k * live t l := by
  suffices prune : ∀ A, ∃ g : BoolFn ι, (∀ x, A x → decisionList t c l f x = g x) ∧ μ g ≤ μ f + k * liveOn t l A by
    obtain ⟨g, same, small⟩ := prune fun _ => True
    rwa [funext fun x => same x trivial]
  induction l with
  | nil => exact fun A => ⟨f, fun _ _ => rfl, by simp [liveOn]⟩
  | cons a l ih =>
    intro A
    obtain ⟨g, same, small⟩ := ih (fun b hb => hk b (List.mem_cons_of_mem _ hb)) fun x => A x ∧ t a x = false
    rw [liveOn]
    by_cases fires : ∃ x, A x ∧ t a x = true
    · refine ⟨decisionList t c [a] g, fun x hx => by simp only [decisionList]; grind, (hμ.decisionList_le_sum _ _).trans ?_⟩
      simp only [List.map_singleton, List.sum_singleton]
      split_ifs with alive <;> push_cast
      · linarith [hk a List.mem_cons_self]
      · obtain ⟨b, hb⟩ := IsConstant.exists_eq (by_contra fun e => alive ⟨e, fires⟩)
        linarith [hb ▸ hμ.const b]
    · exact ⟨g, fun x hx => by simp only [decisionList]; grind, by rwa [ite_eq_right fun e => fires e.2, zero_add]⟩

end Majority
