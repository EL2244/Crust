import FregeModP.Definitions.Principles
/-! # The clauses of `atLeastOne`, `atMostOne` and `forEach`, and their sizes -/
namespace FregeModP
open ProofSystems Finset
variable {V ι : Type} {S : Finset V} {C : Clause V} {m n : ℕ}

@[simp] theorem mem_row {i : Fin m} {e : Cell m n} : e ∈ row i ↔ e.1 = i := by simp [row]

@[simp] theorem mem_column {j : Fin n} {e : Cell m n} : e ∈ column j ↔ e.2 = j := by simp [column]

@[simp] theorem mem_forEach [Fintype ι] {Φ : ι → CNF V} : C ∈ forEach Φ ↔ ∃ i, C ∈ Φ i := by simp [forEach]

theorem mem_atLeastOne : C ∈ atLeastOne S ↔ C = S.toList.map fun v => (v, true) := List.mem_singleton

theorem mem_atMostOne : C ∈ atMostOne S ↔ ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ C = [(v, false), (w, false)] := by
  simp only [atMostOne, List.mem_map, mem_toList, mem_offDiag, Prod.exists]
  grind

theorem card_blocks_le (q N : ℕ) : Fintype.card (Block q N) ≤ N ^ q := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
  exact Nat.choose_le_pow N q

theorem size_append (Φ Ψ : CNF V) : CNF.size (Φ ++ Ψ) = Φ.size + Ψ.size := by simp [CNF.size]

theorem size_forEach [Fintype ι] (Φ : ι → CNF V) : (forEach Φ).size = ∑ i, (Φ i).size := by
  simp [forEach, CNF.size, List.flatMap_def, List.sum_flatten]

theorem size_atLeastOne : (atLeastOne S).size = #S := by simp [CNF.size, atLeastOne]

theorem size_atMostOne : (atMostOne S).size ≤ 2 * (#S * #S) := by
  simp [CNF.size, atMostOne, offDiag_card]
  omega

end FregeModP
