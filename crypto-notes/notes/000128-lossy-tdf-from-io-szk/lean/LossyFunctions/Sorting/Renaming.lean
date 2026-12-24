import LossyFunctions.Hybrids.Blind
import LossyFunctions.Sorting.Numbering

/-!
# Renaming the values

Lemma 8.1. If the old names and the new ones are all different, then the values can be renamed one at a time, in the
order of their new names. Each renaming is a swap of two values.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

section
variable {X : Type} {N : ℕ} {g g' : X → Str N}

/-- The table `g`, in which each value has taken its name from `g'` if that name is below `θ`. -/
def halfRenamed (g g' : X → Str N) (θ : ℕ) (x : X) : Str N := if num (g' x) < θ then g' x else g x

@[simp] theorem halfRenamed_zero : halfRenamed g g' 0 = g := funext fun _ => ite_eq_right (Nat.not_lt_zero _)
@[simp] theorem halfRenamed_all : halfRenamed g g' (2 ^ N) = g' := funext fun _ => ite_eq_left (num_lt _)

theorem halfRenamed_succ (same : SameFibers g g') (fresh : ∀ x x', g x ≠ g' x') (θ : ℕ) :
    ∃ y y', ∀ x, Equiv.swap y y' (halfRenamed g g' θ x) = halfRenamed g g' (θ + 1) x := by
  by_cases occurs : ∃ x, num (g' x) = θ
  · obtain ⟨x₀, rfl⟩ := occurs
    refine ⟨g x₀, g' x₀, fun x => ?_⟩
    have := same x x₀
    have : num (g' x) = num (g' x₀) ↔ g' x = g' x₀ := num_injective.eq_iff
    simp only [halfRenamed, Equiv.swap_apply_def]
    grind
  · refine ⟨0, 0, fun x => ?_⟩
    have : num (g' x) < θ + 1 ↔ num (g' x) < θ := by have := not_exists.1 occurs x; omega
    simp only [halfRenamed, this, Equiv.swap_self, Equiv.refl_apply]

end

variable [Regime] {s : Scale} {X : Index → Type} [∀ i, Bits (X i)] {N : Index → ℕ}

/-- **Lemma 8.1,** when the old and the new names are disjoint. An observer that notices no swap of two values does not
notice if all values get fresh names. -/
theorem near_of_fresh_names {G : ∀ i, (X i → Str (N i)) → ℝ}
    (swap : ∀ g, Small s g → ∀ y y' : ∀ i, Str (N i),
      (fun i => G i (g i)) ~[s] fun i => G i fun x => Equiv.swap (y i) (y' i) (g i x))
    (g g' : ∀ i, X i → Str (N i)) (hg : Small s g) (hg' : Small s g')
    (h : ∀* i, SameFibers (g i) (g' i) ∧ ∀ x x', g i x ≠ g' i x') : (fun i => G i (g i)) ~[s] fun i => G i (g' i) := by
  refine (Near.chain (s := s) (m := fun i => 2 ^ N i) (fun i θ => G i (halfRenamed (g i) (g' i) θ)) (by small)
    fun θ _ => ?_).congr (by simp) (by simp)
  obtain ⟨y, y', step⟩ := choose_two_families (h.mono fun i h => halfRenamed_succ h.1 h.2 (θ i))
  exact (swap _ (by small) y y').trans (.of_eventuallyEq (step.mono fun i e => congrArg (G i) (funext e)))

end LossyFunctions
