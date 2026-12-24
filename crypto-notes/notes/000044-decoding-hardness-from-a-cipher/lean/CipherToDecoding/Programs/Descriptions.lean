import CipherToDecoding.Programs.Rules

/-!
# Descriptions of sparse vectors

A vector of weight at most `W` is described by `W` positions. A program of small cost rebuilds the vector from its
description, by reading each position into its state.
-/

namespace CipherToDecoding
open Complexity Fintype

variable {F : Type} [Fintype F]

/-- **Lemma 10.3(c).** Sparse vectors have short descriptions, from which a program of small cost rebuilds them. -/
theorem exists_description (W : ℕ) {T : ℕ} (fits : card F < 2 ^ T) :
    ∃ (describe : (F → F2) → Fin W × Fin T → F2) (rebuild : (Fin W × Fin T → F2) → F → F2),
      HasProgram rebuild (1 + (W + 1) * (2 * T + 1)) (1 + (W + 1) * (3 * 2 ^ T)) ∧
      (∀ d, hammingNorm (rebuild d) ≤ W) ∧ ∀ v, hammingNorm v ≤ W → rebuild (describe v) = v := by
  classical
  obtain ⟨code, injective⟩ := exists_code (Option F) (k := T) (by rwa [Nat.card_eq_fintype_card, card_option])
  let vector (d : Fin T → F2) : F → F2 := (Function.invFun code d).elim 0 (Pi.single · 1)
  let rebuild (d : Fin W × Fin T → F2) : F → F2 := ∑ w, vector fun t => d (w, t)
  refine ⟨Function.invFun rebuild, rebuild, .sum (card_fin W).le fun w => ?_, fun d => ?_, fun v hv => ?_⟩
  · simpa only [card_fin] using HasProgram.cases (f := fun (d : Fin W × Fin T → F2) t => d (w, t)) (by fun_prop)
      fun d => .const (vector d)
  · exact (Weight.sum_le _ _).trans ((Finset.sum_le_sum fun w _ => Weight.unit_or_zero_le _).trans (by simp))
  · obtain ⟨place, sum⟩ := Weight.exists_sum_of_units hv
    refine Function.invFun_eq ⟨fun p => code (place p.1) p.2, Eq.trans (Finset.sum_congr rfl fun w _ => ?_) sum⟩
    exact congrArg (fun o : Option F => o.elim (0 : F → F2) (Pi.single · 1))
      (Function.leftInverse_invFun injective (place w))

end CipherToDecoding
