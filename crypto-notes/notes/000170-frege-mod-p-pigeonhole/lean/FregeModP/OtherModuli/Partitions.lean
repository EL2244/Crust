import FregeModP.LowerBounds.Locality
/-!
# A bijection would split the points into blocks (Section 12.1)

Each row of the board owns one point, and each column owns `q - 1`. A cell of the matching joins the points of its row
and column into a block. The other points are split into blocks once and for all.
-/
noncomputable section
namespace FregeModP
open ProofSystems Finset
variable {m n k q N : ℕ}

/-- The points can be handed out in any shares that add up to their number. -/
theorem exists_owner {O : Type} [Fintype O] [DecidableEq O] (share : O → ℕ) (total : ∑ o, share o = N) :
    ∃ owner : Fin N → O, ∀ S : Finset O, #{z | owner z ∈ S} = ∑ o ∈ S, share o := by
  have name : Fin N ≃ Σ o, Fin (share o) := Fintype.equivOfCardEq (by simp [total])
  refine ⟨fun z => (name z).1, fun S => ?_⟩
  rw [card_equiv name (t := S.sigma fun _ => univ) (by simp)]
  simp

/-- The counting principle is locally true if the points that the board does not own fill `k` blocks. -/
theorem locallyTrue_count (hq : 1 ≤ q) (total : m + n * (q - 1) + k * q = N) :
    ∃ x : Matching m n → Block q N → Bool, LocallyTrue 1 x (Count q N) := by
  obtain ⟨owner, shares⟩ := exists_owner (N := N) (O := Vertex m n ⊕ Fin k)
    (Sum.elim (Sum.elim (fun _ => 1) fun _ => q - 1) fun _ => q) (by simpa using total)
  let ofCell (e : Cell m n) : Block q N :=
    ⟨_, (shares {.inl (.inl e.1), .inl (.inr e.2)}).trans (by simp; omega)⟩
  let fixed (t : Fin k) : Block q N := ⟨_, (shares {.inr t}).trans (by simp)⟩
  let x (μ : Matching m n) (A : Block q N) : Bool := (∃ e ∈ μ.1, A = ofCell e) ∨ ∃ t, A = fixed t
  have mem_ofCell (z e) : z ∈ (ofCell e).1 ↔ ∃ v, owner z = .inl v ∧ e ∈ cellsAt v := by simp [ofCell]
  have mem_fixed (z t) : z ∈ (fixed t).1 ↔ owner z = .inr t := by simp [fixed]
  have x_iff (μ A) : x μ A ↔ (∃ e ∈ μ.1, A = ofCell e) ∨ ∃ t, A = fixed t := decide_eq_true_iff
  clear_value x fixed ofCell
  refine ⟨x, .forEach fun z => ?_⟩
  have mem_blocks (A : Block q N) : A ∈ ({A | z ∈ A.1} : Finset _) ↔ z ∈ A.1 := by simp
  rcases own : owner z with v | t
  -- A point of the vertex v is in the block of the cell that covers v.
  · have chosen (μ A) (hA : A ∈ ({A | z ∈ A.1} : Finset _)) : x μ A ↔ ∃ e ∈ cellsAt v, e ∈ μ.1 ∧ A = ofCell e := by
      rw [mem_blocks] at hA
      grind
    refine .exactlyOne (W := {v}) le_rfl (fun A hA μ ν same => ?_) (fun μ all => ?_) fun μ A hA A' hA' h h' => ?_
    · rw [Bool.eq_iff_iff, chosen μ A hA, chosen ν A hA]
      exact exists_congr fun e => and_congr_right fun he => by rw [same v (mem_singleton_self v) e he]
    · obtain ⟨e, he, hv⟩ := all v (mem_singleton_self v)
      exact ⟨ofCell e, (mem_blocks _).2 ((mem_ofCell z e).2 ⟨v, own, hv⟩), (x_iff ..).2 (.inl ⟨e, he, rfl⟩)⟩
    · obtain ⟨e, hv, he, rfl⟩ := (chosen μ A hA).1 h
      obtain ⟨e', hv', he', rfl⟩ := (chosen μ A' hA').1 h'
      rw [μ.2.eq_of_cellsAt he he' hv hv']
  -- Any other point is in its fixed block.
  · have chosen (μ A) (hA : A ∈ ({A | z ∈ A.1} : Finset _)) : x μ A ↔ A = fixed t := by
      rw [mem_blocks] at hA
      grind
    refine .exactlyOne (W := ∅) (by simp) (fun A hA μ ν _ => ?_) (fun μ _ => ?_) fun μ A hA A' hA' h h' => ?_
    · rw [Bool.eq_iff_iff, chosen μ A hA, chosen ν A hA]
    · exact ⟨fixed t, (mem_blocks _).2 ((mem_fixed z t).2 own), (x_iff ..).2 (.inr ⟨t, rfl⟩)⟩
    · rw [(chosen μ A hA).1 h, (chosen μ A' hA').1 h']

/-- For fixed `q`, the formula has polynomial size. -/
theorem size_count (q N : ℕ) : (Count q N).size ≤ N * (N ^ q + 2 * (N ^ q * N ^ q)) := by
  have few (S : Finset (Block q N)) : #S ≤ N ^ q := (card_le_univ S).trans (card_blocks_le q N)
  rw [Count, size_forEach]
  refine (sum_le_card_nsmul _ _ (N ^ q + 2 * (N ^ q * N ^ q)) fun z _ => ?_).trans (by simp)
  grw [size_append, size_atLeastOne, size_atMostOne, few]

end FregeModP
