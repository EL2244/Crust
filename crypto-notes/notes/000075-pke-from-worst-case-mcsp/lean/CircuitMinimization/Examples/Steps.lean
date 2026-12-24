import CircuitMinimization.Examples.Learning
import CircuitMinimization.Main

/-! # Tests of the definitions: the objects of the steps exist -/

namespace CircuitMinimization
open Filter

/-- There is a polynomial-time scheme, without any assumption. -/
theorem polyTimeScheme_exists : Nonempty PolyTimeScheme := (the_scheme one_pos).nonempty

/-- At levels that are small compared with the circuits, pseudorandom labels and generators exist without any assumption. -/
theorem labels_and_generators_exist {L : ℕ} (pos : 1 ≤ L) : ∀ᶠ s : ℕ in atTop,
    (∃ J, Nonempty (PseudorandomLabels s s J L)) ∧ Nonempty (Generator (s ^ 5) (2 ^ programBits s) L) := by
  obtain ⟨C, labels⟩ := pseudorandom_labels
  filter_upwards [labels_are_generator 1, eventually_gt_atTop (2 * 2 ^ (C * L))] with s generator large
  obtain ⟨J, few, ⟨labels⟩⟩ := labels pos fun easy => not_learnable_from_few_examples large easy.learnable
  have : C * L < 2 ^ (C * L) := Nat.lt_two_pow_self
  exact ⟨⟨J, ⟨labels⟩⟩, generator (pow_one s).ge (le_trans (by omega) (Nat.le_self_pow two_ne_zero s)) labels⟩

end CircuitMinimization
