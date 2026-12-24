import QuantumIdealCipher.Oracles.Families

/-! # Every finite database is part of some oracle

Start from any oracle, and reprogram it at one entry after another. -/

noncomputable section
namespace QuantumIdealCipher.Oracle
variable {σ : Shape} {V : Type}

/-- An oracle can be made to contain `e`, and keep the entries that share no point with `e`. -/
theorem exists_insert (O : Oracle σ V) (e : Entry σ V) : ∃ O' : Oracle σ V,
    e ∈ O'.entries ∧ ∀ e' ∈ O.entries, (∀ back, e'.point back ≠ e.point back) → e' ∈ O'.entries := by
  obtain ⟨ρ, -, reprograms⟩ := exists_reprogramming (e.point false) (O.answer (e.point false)) (e.answer false)
  obtain ⟨changes, keeps⟩ := reprograms O
  refine ⟨ρ O, e.point_entry false ▸ entry_mem_iff.2 (changes rfl), fun e' old apart => ?_⟩
  refine keeps e' old (apart false) (fun excludes => apart false ?_) fun excludes => apart true ?_
  · rw [eq_of_same_point old (O.entryAt_mem _) excludes]
    exact O.entryAt_matches (e.point false)
  · rwa [Entry.Excludes, Entry.point_entry] at excludes

theorem exists_extension {A : Set (Entry σ V)} (finite : A.Finite)
    (database : ∀ e ∈ A, ∀ e' ∈ A, ∀ back, e.point back = e'.point back → e = e') :
    ∃ O : Oracle σ V, A ⊆ O.entries := by
  refine finite.induction_on_subset (motive := fun B _ => ∃ O : Oracle σ V, B ⊆ O.entries) A ⟨default, by simp⟩ ?_
  rintro e B he sub new ⟨O, old⟩
  obtain ⟨O', added, keeps⟩ := O.exists_insert e
  refine ⟨O', Set.insert_subset added fun e' he' => keeps e' (old he') fun back same => ?_⟩
  exact new (database e' (sub he') e he back same ▸ he')

end QuantumIdealCipher.Oracle
