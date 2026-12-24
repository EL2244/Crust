import Mathlib
import Shared.ProofSystems.ParityResolution.Basic
import Shared.Complexity.Definitions.Encoding
/-!
# Writing a short refutation down

A resolution refutation with few lines gives a Res(⊕) refutation with few bits, since a line need not repeat a literal
or mention one that is not in the formula.
-/
namespace DenseCNF.Search
open ProofSystems Complexity
variable {V : Type} [Coded V]

theorem codeLength_cons (a : V) (l : List V) : codeLength (a :: l) = codeLength a + codeLength l + 1 :=
  congrArg (· + 1) List.length_append

theorem codeLength_le_of_sublist {l l' : List V} (h : l.Sublist l') : codeLength l ≤ codeLength l' := by
  induction h <;> grind [codeLength_cons]

/-- Enough bits for `Φ` and for `S` lines, each of which has all its literals. -/
noncomputable def bitsFor (Φ : CNF V) (S : ℕ) : ℕ :=
  S * (codeLength (Clause.toLinear Φ.flatten) + 1) + codeLength Φ.toLinear

theorem exists_few_bits {Φ R : CNF V} {S : ℕ} (refutes : Resolution.Refutation Φ R) (size : R.length ≤ S) :
    ∃ lines, ParityResolution.Refutation Φ.toLinear lines ∧ codeLength lines ≤ bitsFor Φ S := by
  classical
  let trim (C : Clause V) := Clause.toLinear (Φ.flatten.filter (· ∈ C))
  have holds (C x) : (trim C).Holds x ↔ ∃ l ∈ Φ.flatten, l ∈ C ∧ x l.1 = l.2 := by
    simp only [trim, Clause.holds_toLinear, Clause.Holds, List.mem_filter, decide_eq_true_eq, and_assoc]
  have axioms (lines) (sub : lines ⊆ Φ.toLinear) : Derivation (ParityResolution.Infers Φ.toLinear) lines := by
    induction lines with
    | nil => exact .nil
    | cons C lines ih => exact (ih (List.subset_of_cons_subset sub)).cons (.clause (sub (.head _))) (by simp)
  have derives {R} (h : Derivation (Resolution.Infers Φ) R) :
      Derivation (ParityResolution.Infers Φ.toLinear) (R.map trim ++ Φ.toLinear) := by
    induction h with
    | nil => exact axioms _ (.refl _)
    | cons _ step earlier ih =>
      cases step with
      | @clause A _ hA sub =>
        refine ih.cons (.implied (A := A.toLinear) (B := A.toLinear) fun x h _ => ?_)
          (by simpa using .inr (List.mem_map_of_mem hA))
        obtain ⟨l, hl, true_at⟩ := Clause.holds_toLinear.1 h
        exact (holds _ x).2 ⟨l, List.mem_flatten_of_mem hA hl, sub hl, true_at⟩
      | @weaken A _ sub =>
        exact ih.cons (.implied (A := trim A) (B := trim A) fun x => by simp only [holds]; grind) (by grind)
      | @resolve A B _ v left right =>
        exact ih.cons (.implied (A := trim A) (B := trim B) fun x => by simp only [holds]; grind) (by grind)
  have bits (R : CNF V) : codeLength (R.map trim ++ Φ.toLinear) ≤ bitsFor Φ R.length := by
    induction R with
    | nil => simp [bitsFor]
    | cons C R ih =>
      have : codeLength (trim C) ≤ codeLength (Clause.toLinear Φ.flatten) :=
        codeLength_le_of_sublist (List.filter_sublist.map _)
      simp only [bitsFor, List.map_cons, List.cons_append, codeLength_cons, List.length_cons] at ih ⊢
      linarith
  refine ⟨_, ⟨derives refutes.1, List.mem_append_left _ (List.mem_map.2 ⟨[], refutes.2, ?_⟩)⟩, (bits R).trans ?_⟩
  · simp only [trim, List.not_mem_nil, decide_false, List.filter_false]; rfl
  · unfold bitsFor; gcongr

end DenseCNF.Search
