import LogDepthKeys.Classes.NC2
import LogDepthKeys.Programs.Evaluation

/-! # The class `⊕L/poly`

It is closed under affine majority reductions by Lemma 7.2 (a), and it lies in `NC²`. -/

noncomputable section

namespace LogDepthKeys

open Complexity Finset Matrix

/-- The parity branching programs of the statements, as a model. -/
def HasParityProgram : Model := fun ℓ f s => ∃ B : ParityProgram ℓ, ℓ + B.size ≤ s ∧ ∀ x, B.paths x B.size = f x

variable {ℓ s s' N : ℕ} {f : Str ℓ → F2}

theorem HasParityProgram.mono (h : HasParityProgram f s) (hs : s ≤ s') : HasParityProgram f s' :=
  h.imp fun _ h => ⟨h.1.trans hs, h.2⟩

/-- An affine label is itself a small program. -/
theorem HasParityProgram.hasProgram (h : HasParityProgram f s) : HasProgram (coords _) (s ^ 3) f := by
  obtain ⟨B, size, value⟩ := h
  have paths : IsPathSum (fun i j x => B.linear i j ⬝ᵥ x + B.constant i j) B.size fun j x => B.paths x j :=
    ⟨fun x => by rw [ParityProgram.paths], fun j _ x => by rw [ParityProgram.paths, sum_range]⟩
  refine ((paths.hasProgram fun i j => (HasProgram.sum (s := univ) (M := s) (by simp; omega) fun l =>
    (HasProgram.input (mem_bitsOf _ l)).const_mul _).add_const _).mono ?_).congr fun x => (value x).symm
  calc _ ≤ s * (s * (s * 1)) := by gcongr <;> omega
    _ = _ := by ring

/-- Conversely, constants and input bits are affine labels. -/
theorem HasProgram.hasParityProgram (h : HasProgram (coords _) N f) : HasParityProgram f (ℓ + N + 1) := by
  obtain ⟨label, node, labels, paths, rfl⟩ := h.exists_paths
  have affine {g : Str ℓ → F2} (hg : HasDepth (coords _) 0 g) : ∃ a b, ∀ x, a ⬝ᵥ x + b = g x := by
    cases hg with
    | input hg => exact hg.elim fun i hi => ⟨Pi.single i 1, 0, by simp [← hi]⟩
    | const c => exact ⟨0, c, by simp⟩
  choose a b same using fun i j => affine (labels i j)
  suffices ∀ x, ∀ j ≤ N + 1, (ParityProgram.mk (N + 1) a b).paths x j = node j x from
    ⟨⟨N + 1, a, b⟩, le_rfl, fun x => this x _ le_rfl⟩
  intro x j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain _ | j := j
    · rw [ParityProgram.paths, paths.zero]
    · rw [ParityProgram.paths, paths.succ j hj, sum_range]
      exact sum_congr rfl fun i _ => congrArg₂ _ (ih i i.2 (i.2.le.trans hj)) (same _ _ x)

theorem isRobust_hasParityProgram : IsRobust HasParityProgram where
  mono := .mono
  formula hd hℓ hf := hf.hasProgram.hasParityProgram.mono
    (Nat.le_of_succ_le (add_le_two_pow_eight hd hℓ (Nat.pow_le_pow_right two_pos (by omega))))
  comp {_ _ _ _ g} hd hℓ hf hg :=
    (hf.hasProgram.subst g (Set.forall_mem_range.2 fun i => (hg i).hasProgram)).hasParityProgram.mono
      (Nat.le_of_succ_le (add_le_two_pow_eight hd hℓ (le_of_eq (by ring))))

/-- `⊕L/poly ⊆ NC²`. -/
theorem Family.parityL_subset_NC : Family.ParityL ⊆ Family.NC 2 := by
  rintro g ⟨C, large⟩
  refine Family.mem_NC_two C 180 (large.mono fun n small k hk room => ?_)
  have program : HasParityProgram (g.fn n) (2 ^ k) := HasParityProgram.mono small room
  have circuit := (program.hasProgram.mono (pow_mul 2 k 3).ge).circ (by omega)
  exact ⟨program.elim fun _ h => by omega,
    circuit.mono (Nat.pow_le_pow_right two_pos (by omega)) (le_of_eq (by ring))⟩

end LogDepthKeys
