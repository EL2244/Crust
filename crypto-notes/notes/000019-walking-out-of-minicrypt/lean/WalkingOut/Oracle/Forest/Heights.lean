import WalkingOut.Oracle.Forest.Definitions

/-!
# Paths in a forest

Every letter advances the clock. So the height of a label, and whether it can be reached, depend only on the cells with
an earlier clock.
-/

namespace WalkingOut.Oracle.Forest
open Function
variable {W : Forest} {Λ Λ' : W.Label → ℕ → Prop} {K K' : W.Cell → Prop} {x x' y : W.Config} {h : W.Label} {t t' : ℕ}
  {c : W.Cell} {b : Bool} {S S' : Finset W.Label} {U : Finset W.Cell}

/-! ## One cell -/

theorem clock_child (x : W.Config) (c : W.Cell) : W.clock (child x c) = W.clock (W.parent c) + 1 := W.clock_childOf _ _

theorem clock_parent_lt (x : W.Config) (c : W.Cell) : W.clock (W.parent c) < W.clock (child x c) :=
  (clock_child x c).ge

theorem unfixed_child (x : W.Config) (c : W.Cell) : W.Unfixed (child x c) ↔ W.Unfixed (W.parent c) :=
  W.unfixed_childOf _ _

theorem not_root_child (x : W.Config) (c : W.Cell) (t : ℕ) : ¬W.root (child x c) t := W.not_root_childOf _ _ _

theorem child_congr (same : x (c, false) = x' (c, false)) : child x c = child x' c := congrArg (W.childOf c) same

theorem isCorrect_congr (same : x (c, true) = x' (c, true)) : IsCorrect x c ↔ IsCorrect x' c :=
  iff_of_eq (congrArg (W.Correct c) same)

theorem child_update_ne {j : W.Cell × Bool} (ne : (c, false) ≠ j) (v : W.Value j.1) :
    child (update x j v) c = child x c := child_congr (update_of_ne ne _ _)

@[simp] theorem child_update (v : W.Value c) : child (update x (c, false) v) c = W.childOf c v := by simp [child]

@[simp] theorem isCorrect_update (v : W.Value c) : IsCorrect (update x (c, true) v) c ↔ W.Correct c v := by
  simp [IsCorrect]

theorem patch_fix (fixed : Fixed U c) (b : Bool) : patch U x y (c, b) = x (c, b) := mix_pos fixed

theorem patch_free (free : ¬Fixed U c) (b : Bool) : patch U x y (c, b) = y (c, b) := mix_neg free

@[simp] theorem patch_patch (U : Finset W.Cell) (x y z : W.Config) : patch U (patch U x y) z = patch U x z := mix_mix ..

/-- The labels that the cells `U` lead from or to. -/
def endpoints (U : Finset W.Cell) (x : W.Config) : Finset W.Label := U.image W.parent ∪ U.image (child x)

open Finset in
theorem card_endpoints_le (U : Finset W.Cell) (x : W.Config) : #(endpoints U x) ≤ 2 * #U :=
  (card_union_le ..).trans (two_mul #U ▸ add_le_add card_image_le card_image_le)

/-! ## Heights -/

theorem HeightVia.mono (path : HeightVia Λ K x h t) (le : t ≤ t') : HeightVia Λ K x h t' := by
  induction path generalizing t' with
  | base start low => exact .base start (low.trans le)
  | step allowed _ correct ih => exact .step allowed (ih (by omega)) correct

/-- A path is empty or has a last cell. -/
theorem HeightVia.inv (path : HeightVia Λ K x h t) :
    (∃ s, Λ h s ∧ s ≤ t) ∨ ∃ c, K c ∧ child x c = h ∧ HeightVia Λ K x (W.parent c) (t + W.drop c) ∧ IsCorrect x c := by
  cases path with
  | base start low => exact .inl ⟨_, start, low⟩
  | step allowed path correct => exact .inr ⟨_, allowed, rfl, path, correct⟩

theorem HeightVia.step' (allowed : K c) (leads : child x c = h) (path : HeightVia Λ K x (W.parent c) (t + W.drop c))
    (correct : IsCorrect x c) : HeightVia Λ K x h t := leads ▸ .step allowed path correct

/-- A path carries over to another configuration in which its starting point and its cells still serve. -/
theorem HeightVia.congr (path : HeightVia Λ K x h t) (starts : ∀ h t, Λ h t → HeightVia Λ' K' x' h t)
    (cells : ∀ c s, K c → W.clock (W.parent c) < W.clock h → HeightVia Λ K x (W.parent c) s → IsCorrect x c →
      K' c ∧ child x' c = child x c ∧ IsCorrect x' c) : HeightVia Λ' K' x' h t := by
  induction path with
  | base start low => exact (starts _ _ start).mono low
  | @step c t allowed path correct ih =>
    obtain ⟨allowed', leads, correct'⟩ := cells c _ allowed (clock_parent_lt x c) path correct
    exact .step' allowed' leads (ih fun d s k earlier => cells d s k (earlier.trans (clock_parent_lt x c))) correct'

theorem HeightVia.imp (path : HeightVia Λ K x h t) (starts : ∀ h t, Λ h t → Λ' h t) (cells : ∀ c, K c → K' c) :
    HeightVia Λ' K' x h t :=
  path.congr (fun _ _ start => .base (starts _ _ start) le_rfl)
    fun c _ allowed _ _ correct => ⟨cells c allowed, rfl, correct⟩

/-- A path uses only cells with an earlier clock. -/
theorem HeightVia.of_earlier (path : HeightVia Λ K x h t)
    (same : ∀ c b, W.clock (W.parent c) < W.clock h → x' (c, b) = x (c, b)) : HeightVia Λ K x' h t :=
  path.congr (fun _ _ start => .base start le_rfl) fun c _ allowed earlier _ correct =>
    ⟨allowed, child_congr (same c _ earlier), (isCorrect_congr (same c _ earlier)).2 correct⟩

/-- So changing a cell has no effect on the heights up to its clock. -/
theorem HeightVia.of_update {v : W.Value c} (path : HeightVia Λ K (update x (c, b) v) h t)
    (le : W.clock h ≤ W.clock (W.parent c)) : HeightVia Λ K x h t :=
  path.of_earlier fun _ _ earlier => (update_of_ne (by rintro ⟨⟩; omega) ..).symm

theorem HeightVia.reach (path : HeightVia Λ K x h t) (starts : ∀ h t, Λ h t → Reach S x h) : Reach S x h := by
  induction path with
  | base start _ => exact starts _ _ start
  | step _ _ _ ih => exact .step ih

/-- A label that is not dead can be reached. -/
theorem HeightLe.reach (path : HeightLe x h t) : Reach S x h := HeightVia.reach path fun _ _ => .root

/-- A child has its height from its parent, unless another node has the same label. -/
theorem heightLe_child_iff (unique : ∀ d, Reach ∅ x (W.parent d) → child x d = child x c → d = c) :
    HeightLe x (child x c) t ↔ IsCorrect x c ∧ HeightLe x (W.parent c) (t + W.drop c) := by
  refine ⟨fun path => ?_, fun ⟨correct, above⟩ => .step trivial above correct⟩
  obtain ⟨_, root, -⟩ | ⟨d, -, leads, above, correct⟩ := path.inv
  · exact absurd root (not_root_child x c _)
  · obtain rfl := unique d (HeightLe.reach above) leads
    exact ⟨correct, above⟩

/-! ## Reachable labels -/

theorem Reach.inv (path : Reach S x h) : (∃ t, W.root h t) ∨ h ∈ S ∨ ∃ c, child x c = h ∧ Reach S x (W.parent c) := by
  cases path with
  | root root => exact .inl ⟨_, root⟩
  | base mem => exact .inr (.inl mem)
  | step path => exact .inr (.inr ⟨_, rfl, path⟩)

theorem Reach.congr (path : Reach S x h) (same : ∀ c, W.clock (W.parent c) < W.clock h → child x' c = child x c) :
    Reach S x' h := by
  induction path with
  | root root => exact .root root
  | base mem => exact .base mem
  | @step c _ ih =>
    exact same c (clock_parent_lt x c) ▸ .step (ih fun d earlier => same d (earlier.trans (clock_parent_lt x c)))

theorem Reach.mono (path : Reach S x h) (more : S ⊆ S') : Reach S' x h := by
  induction path with
  | root root => exact .root root
  | base mem => exact .base (more mem)
  | step _ ih => exact .step ih

/-- Changing a cell has no effect on which labels up to its clock can be reached. -/
theorem Reach.of_update {v : W.Value c} (path : Reach S (update x (c, b) v) h) (le : W.clock h ≤ W.clock (W.parent c)) :
    Reach S x h :=
  path.congr fun _ earlier => (child_update_ne (j := (c, b)) (by rintro ⟨⟩; omega) v).symm

end WalkingOut.Oracle.Forest
