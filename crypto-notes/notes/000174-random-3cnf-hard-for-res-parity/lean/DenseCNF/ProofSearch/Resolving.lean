import DenseCNF.Differs
import Shared.ProofSystems.Derivation.Cost
import Shared.ProofSystems.Resolution.Basic
/-!
# Three ways to build a resolution derivation

We can argue by cases on the value of a string, resolve away the literals of a clause one by one, and derive a list of
lemmas that are then used any number of times.
-/
namespace DenseCNF.Search
open ProofSystems
variable {V : Type} {Φ given : CNF V} {A C : Clause V} {ℓ a c : ℕ}

/-- `Derives Φ given C c`: once the lines `given` have been derived from `Φ`, at most `c` more lead to `C`. -/
abbrev Derives (Φ : CNF V) := DerivableAtCost (Resolution.Infers Φ) fun _ => 1

theorem Derives.of_clause (hA : A ∈ Φ) (sub : A ⊆ C) : Derives Φ given C 1 := .infer₀ (.clause hA sub)

/-- If `C` follows whatever string `p` spells, then it follows by resolving on the bits of `p`. -/
theorem Derives.by_cases (p : Fin ℓ → V) (h : ∀ q, Derives Φ given (differs p q ++ C) c) :
    Derives Φ given C (2 ^ ℓ * (c + 1)) := by
  induction ℓ generalizing c with
  | zero => exact .mono (by simpa [differs] using h default) (by omega)
  | succ ℓ ih =>
    refine (ih (fun j => p j.succ) fun q => .infer₂ (.resolve (p 0) ?_ ?_) (h (Fin.cons false q))
      (h (Fin.cons true q))).mono (le_of_eq (by ring)) <;> simp [differs, List.ofFn_succ]

/-- The literals of `A` can be resolved away one by one. -/
theorem Derives.resolve_away (start : Derives Φ given (A ++ C) a)
    (h : ∀ l ∈ A, Derives Φ given ((l.1, !l.2) :: C) c) : Derives Φ given C (a + A.length * (c + 1)) := by
  induction A generalizing a with
  | nil => simpa using start
  | cons l A ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
    have resolved : Derives Φ given (A ++ C) (a + (c + 1)) := by
      obtain ⟨v, _ | _⟩ := l
      · exact .mono (.infer₂ (.resolve v (by grind) (by grind)) first start) (by omega)
      · exact .infer₂ (.resolve v (by grind) (by grind)) start first
    exact (ih resolved rest).mono (by rw [List.length_cons]; linarith)

/-- Lemmas are paid for once. -/
theorem Derives.of_lemmas {lemmas : CNF V} (each : ∀ A ∈ lemmas, Derives Φ given A c) (h : Derives Φ lemmas C a) :
    Derives Φ given C (lemmas.length * c + a) := by
  replace h : Derives Φ (lemmas ++ given) C a := h.weaken (List.subset_append_left _ _)
  induction lemmas generalizing a with
  | nil => simpa using h
  | cons A lemmas ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 each
    exact (ih rest ((first.weaken (List.subset_append_right _ _)).cut h)).mono (by rw [List.length_cons]; linarith)

theorem Derives.refutation (h : Derives Φ [] [] c) : ∃ lines, Resolution.Refutation Φ lines ∧ lines.length ≤ c := by
  obtain ⟨lines, derivation, -, empty, size⟩ := h [] .nil (List.Subset.refl _)
  exact ⟨lines, ⟨derivation, empty⟩, by simpa using size⟩

end DenseCNF.Search
