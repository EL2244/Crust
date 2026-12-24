import FregeModP.LowerBounds.Locality
/-! # The pigeonhole principles are locally true on a board (Section 11.1) -/
noncomputable section
namespace FregeModP
open ProofSystems Finset
variable {m n M N : ℕ}

theorem nil_notMem_FPHP (hn : 0 < n) : [] ∉ FPHP m n := by
  have nonempty (i : Fin m) : (row i : Finset (Cell m n)) ≠ ∅ := ne_empty_of_mem (a := (i, ⟨0, hn⟩)) (mem_row.2 rfl)
  simp [FPHP, PHP, mem_atLeastOne, mem_atMostOne, nonempty]

/-- The clauses of FPHP are locally true for a one-to-one seating in which each pigeon and each hole looks at one
vertex of the board, and a pigeon has a hole if its vertex is matched. -/
theorem locallyTrue_seating {x : Matching m n → Cell M N → Bool}
    (oneToOne : ∀ μ e e', x μ e → x μ e' → (e.1 = e'.1 ↔ e.2 = e'.2))
    (pigeon : ∀ i, ∃ W, #W ≤ 1 ∧ (∀ j, Determines W (x · (i, j))) ∧ ∀ μ, (∀ v ∈ W, Covers μ v) → ∃ j, x μ (i, j))
    (hole : ∀ j, ∃ W, #W ≤ 1 ∧ ∀ i, Determines W (x · (i, j))) : LocallyTrue 1 x (FPHP M N) := by
  refine .append (.append (.forEach fun i => ?_) (.forEach fun j => ?_)) (.forEach fun i => ?_)
  · obtain ⟨W, one, determined, seated⟩ := pigeon i
    exact .atLeastOne one (fun e he => mem_row.1 he ▸ determined <| e.2) fun μ all =>
      (seated μ all).elim fun j h => ⟨(i, j), mem_row.2 rfl, h⟩
  · obtain ⟨W, one, determined⟩ := hole j
    exact .atMostOne one (fun e he => mem_column.1 he ▸ determined <| e.1) fun μ e he e' he' h h' => by
      have := oneToOne μ e e' h h'
      grind [mem_column]
  · obtain ⟨W, one, determined, -⟩ := pigeon i
    exact .atMostOne one (fun e he => mem_row.1 he ▸ determined <| e.2) fun μ e he e' he' h h' => by
      have := oneToOne μ e e' h h'
      grind [mem_row]

theorem determines_cell {v : Vertex m n} {e : Cell m n} (h : e ∈ cellsAt v) :
    Determines {v} fun μ => decide (e ∈ μ.1) :=
  fun _ _ same => decide_eq_decide.2 (same v (mem_singleton_self v) e h)

/-- Ignore all but `M` of the pigeons of the board. -/
theorem locallyTrue_FPHP (h : M ≤ m) :
    LocallyTrue 1 (fun (μ : Matching m n) (e : Cell M n) => (e.1.castLE h, e.2) ∈ μ.1) (FPHP M n) := by
  refine locallyTrue_seating (fun μ e e' he he' => ?_)
    (fun i => ⟨{.inl (i.castLE h)}, le_rfl, fun j => determines_cell (by simp), fun μ all => ?_⟩)
    fun j => ⟨{.inr j}, le_rfl, fun i => determines_cell (by simp)⟩
  · simpa [Fin.ext_iff] using μ.2 _ (of_decide_eq_true he) _ (of_decide_eq_true he')
  · obtain ⟨e, he, row⟩ := all _ (mem_singleton_self _)
    exact ⟨e.2, by simpa [← mem_cellsAt_inl.1 row] using he⟩

/-- With all the pigeons of the board, the holes are occupied as well. -/
theorem locallyTrue_ontoFPHP (m n : ℕ) : LocallyTrue 1 (fun (μ : Matching m n) e => e ∈ μ.1) (ontoFPHP m n) := by
  refine (locallyTrue_FPHP le_rfl).append (.forEach fun j => ?_)
  refine .atLeastOne (W := {.inr j}) le_rfl (fun e he => determines_cell (v := .inr j) (e := e) he) fun μ all => ?_
  obtain ⟨e, he, column⟩ := all _ (mem_singleton_self _)
  exact ⟨e, column, decide_eq_true he⟩

/-- With a surplus of `b`, the residues modulo `b` split the first pigeons and holes into `b` blocks of `n + 1` pigeons
and `n` holes. Every block copies the matching. Each further hole `j` has the pigeon `j + b`. -/
def seatInBlocks (b : ℕ) (μ : Matching m n) (s : Cell M N) : Bool :=
  (∃ e ∈ μ.1, e.1 = s.1.val / b ∧ e.2 = s.2.val / b ∧ s.1.val / b ≤ n ∧ s.1.val % b = s.2.val % b) ∨
    (n ≤ s.2.val / b ∧ s.1 = s.2.val + b)

theorem locallyTrue_seatInBlocks {b : ℕ} (hb : 0 < b) (hm : n < m) (room : n * b ≤ N) :
    LocallyTrue 1 (seatInBlocks (m := m) (n := n) b) (FPHP (N + b) N) := by
  have shift (j : ℕ) : (j + b) / b = j / b + 1 := Nat.add_div_right j hb
  have digits (i j : ℕ) : i / b = j / b → i % b = j % b → i = j := Nat.ext_div_mod
  refine locallyTrue_seating ?_ (fun i => ?_) fun j => ?_
  · rintro μ ⟨i, j⟩ ⟨i', j'⟩
    simp only [seatInBlocks, decide_eq_true_eq, Fin.ext_iff]
    rintro (⟨e, he, h⟩ | h) (⟨e', he', h'⟩ | h')
    · have := μ.2 e he e' he'
      have := digits i i'
      have := digits j j'
      grind
    · have := shift j'
      grind
    · have := shift j
      grind
    · omega
  · by_cases inBlock : i.val / b ≤ n
    · refine ⟨{.inl ⟨i / b, by omega⟩}, le_rfl, fun j μ ν same => ?_, fun μ all => ?_⟩
      · simp only [mem_singleton, forall_eq, mem_cellsAt_inl, Fin.ext_iff] at same
        exact decide_eq_decide.2 (or_congr_left (exists_congr fun e => and_congr_left fun h => same e h.1))
      · obtain ⟨e, he, row⟩ := all _ (mem_singleton_self _)
        have residue := Nat.mod_lt i hb
        refine ⟨⟨i % b + e.2 * b, by nlinarith only [room, residue, e.2.2]⟩, decide_eq_true (.inl ⟨e, he, ?_⟩)⟩
        simp [mem_cellsAt_inl.1 row, inBlock, Nat.add_mul_div_right _ _ hb]
    · obtain ⟨j, hj⟩ : ∃ j, i.val = j + b := ⟨i - b, by have := @Nat.div_eq_of_lt i b; omega⟩
      refine ⟨∅, by simp, fun j μ ν _ => by simp [seatInBlocks, inBlock], fun μ _ => ?_⟩
      exact ⟨⟨j, by omega⟩, decide_eq_true (.inr ⟨by rw [hj, shift] at inBlock; dsimp only; omega, hj⟩)⟩
  · refine ⟨(univ.filter fun k : Fin n => k = j.val / b).image .inr, card_image_le.trans (card_le_one.2 (by grind)),
      fun i μ ν same => ?_⟩
    exact decide_eq_decide.2 (or_congr_left (exists_congr fun e => and_congr_left fun h =>
      same (.inr e.2) (by simpa using h.2.1) e (by simp)))

end FregeModP
