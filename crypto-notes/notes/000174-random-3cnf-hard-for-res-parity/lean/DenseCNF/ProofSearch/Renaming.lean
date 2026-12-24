import DenseCNF.Definitions
import Shared.ProofSystems.ParityResolution.Basic
/-!
# Renaming variables

The reduction has to number the variables of its formula. This keeps its length, and both bounds on the size of its
refutations.
-/
namespace DenseCNF.Search
open ProofSystems Function
variable {V W : Type} (f : V → W) {Φ : CNF V} {S : ℝ}

def rename (Φ : CNF V) : CNF W := Φ.map fun C => C.map fun l => (f l.1, l.2)

theorem size_rename : (rename f Φ).size = Φ.size := by simp [CNF.size, rename, comp_def]

theorem holds_rename {x : W → Bool} : (rename f Φ).Holds x ↔ Φ.Holds (x ∘ f) := by
  simp only [CNF.Holds, rename, List.forall_mem_map]
  simp only [Clause.Holds, List.mem_map, exists_exists_and_eq_and, comp]

theorem satisfiable_of_rename (h : (rename f Φ).Satisfiable) : Φ.Satisfiable :=
  h.elim fun x hx => ⟨x ∘ f, (holds_rename f).1 hx⟩

/-- A renaming is undone by any map that restores the variables that occur. -/
theorem rename_rename {g : W → V} (h : ∀ C ∈ Φ, ∀ l ∈ C, g (f l.1) = l.1) : rename g (rename f Φ) = Φ := by
  simp only [rename, List.map_map, comp_def]
  exact (List.map_congr_left fun C hC => (List.map_congr_left fun l hl => by rw [h C hC l hl]; rfl).trans
    (List.map_id C)).trans (List.map_id Φ)

theorem hasResolutionRefutation_rename (h : HasResolutionRefutation Φ S) :
    HasResolutionRefutation (rename f Φ) S := by
  obtain ⟨lines, ⟨derivation, empty⟩, size⟩ := h
  refine ⟨rename f lines, ⟨derivation.map _ fun ps C step => ⟨_, ?_, .refl _⟩, List.mem_map.2 ⟨[], empty, rfl⟩⟩,
    by simpa [rename] using size⟩
  cases step with
  | clause hA sub => exact .clause (List.mem_map_of_mem hA) (List.map_subset _ sub)
  | weaken sub => exact .weaken (List.map_subset _ sub)
  | resolve v left right => exact .resolve (f v) (List.map_subset _ left) (List.map_subset _ right)

theorem parity_map (x : W → Bool) (vs : List V) : parity x (vs.map f) = parity (x ∘ f) vs := by
  induction vs <;> simp [parity, *]

theorem needsSize_of_rename (h : NeedsSize (rename f Φ).toLinear S) : NeedsSize Φ.toLinear S := by
  rintro lines ⟨derivation, empty⟩
  let renamed (C : LinearClause V) : LinearClause W := C.map fun e => (e.1.map f, e.2)
  have holds (C x) : (renamed C).Holds x ↔ C.Holds (x ∘ f) := by
    simp only [renamed, LinearClause.Holds, List.mem_map, exists_exists_and_eq_and, parity_map]
  rw [← List.length_map renamed]
  refine h _ ⟨derivation.map renamed fun ps C step => ⟨_, ?_, .refl _⟩, List.mem_map.2 ⟨[], empty, rfl⟩⟩
  cases step with
  | clause hC =>
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hC
    exact .clause (List.mem_map.2 ⟨_, List.mem_map_of_mem hA, by simp [renamed, Clause.toLinear]⟩)
  | implied follows => exact .implied fun x => by simpa only [holds] using follows (x ∘ f)

theorem needsSize_rename [Nonempty V] (injective : Injective f) (h : NeedsSize Φ.toLinear S) :
    NeedsSize (rename f Φ).toLinear S :=
  needsSize_of_rename (invFun f) (by rwa [rename_rename f fun _ _ l _ => leftInverse_invFun injective l.1])

end DenseCNF.Search
