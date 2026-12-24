import ShiftConjugacy.NegativeCoefficients.Hubs.RichHubs
/-!
A negative edge is a forbidden path. If G = Y + Z + T - YZ with Y, Z and T non-negative, we read G as the graph Y + Z +
T in which an edge of Y may not be followed by an edge of Z. A genuine graph with two copies of each vertex enforces
this rule. Its presentation is the matrix N_{Y,Z} of (6.2).

As in the proof of Proposition 6.1, a change of Y, a change of Z and a move on N = I - G are each a move on N_{Y,Z}.
-/
namespace ShiftConjugacy.Signed
open PowerSeries Matrix Finset Filter
noncomputable section
variable {τ ι : Type} [Fintype ι] [DecidableEq ι]
variable {N N' Y Y' Z Z' Q : SeriesMatrix ι} {m m' : Matrix τ ι Series}

/-- The matrix N_{Y,Z}. A marking m of N gives it the marking (m, 0). -/
def doubling (N Y Z : SeriesMatrix ι) : SeriesMatrix (ι ⊕ ι) := fromBlocks (1 - Z) (-1) (N - (1 - Y) * (1 - Z)) (1 - Y)

/-- The pair (Y, Z) is suitable for N = I - G: the matrix T = G + YZ - Y - Z is non-negative. -/
structure Suitable (N Y Z : SeriesMatrix ι) : Prop where
  mem : MatrixIn polys N
  acyclic : Acyclic N
  y : ∀ i j, Edges (Y i j)
  z : ∀ i j, Edges (Z i j)
  nonneg : EntriesNonneg ((1 - Y) * (1 - Z) - N)

theorem Suitable.y_polys (h : Suitable N Y Z) : MatrixIn polys Y := fun i j => (h.y i j).mem

theorem Suitable.z_polys (h : Suitable N Y Z) : MatrixIn polys Z := fun i j => (h.z i j).mem

/-- **The doubled matrix is a graph.** The only new edges of length 0 go from the first copy of a vertex to the
second. -/
theorem Suitable.presentation (h : Suitable N Y Z) : Presentation (doubling N Y Z) := by
  have := h.y_polys; have := h.z_polys; have := h.mem
  obtain ⟨ht, hd⟩ := h.acyclic
  have e : 1 - doubling N Y Z = fromBlocks Z 1 ((1 - Y) * (1 - Z) - N) Y := by simp [doubling, one_sub_blocks]
  refine ⟨by unfold doubling; mem,
    e ▸ entriesNonneg_blocks.2 ⟨fun i j => (h.z i j).nonneg, .one, h.nonneg, fun i j => (h.y i j).nonneg⟩,
    Sum.elim (fun i => 2 * ht i + 1) (fun i => 2 * ht i), ?_⟩
  rw [e, show (1 - Y) * (1 - Z) - N = 1 - N + (Y * Z - Y - Z) by noncomm_ring]
  refine descends_blocks.2 ⟨fun i j _ => (h.z i j).const, fun i j hij => ?_,
    Descends.add (fun i j hij => hd i j (by simp at hij; omega)) fun i j _ => ?_, fun i j _ => (h.y i j).const⟩
  · rw [one_apply_ne (by rintro rfl; simp at hij), map_zero]
  · simp [Matrix.mul_apply, fun i j => (h.y i j).const, (h.z i j).const]

/-- Multiplies out an identity between block matrices, and compares the four blocks. -/
macro "block_eq" : tactic => `(tactic| (
  simp only [doubling, fromBlocks_multiply, fromBlocks_add, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring))

/-- A change of Y adds combinations of the upper rows to the lower rows. -/
theorem Suitable.change_y (h : Suitable N Y Z) (h' : Suitable N Y' Z) (m : Matrix τ ι Series) :
    Chain (doubling N Y Z) (fromCols m 0) (doubling N Y' Z) (fromCols m 0) :=
  chain_row _ h.presentation h'.presentation (.blocks .zero .zero (h'.y_polys.sub h.y_polys) .zero) (separated_lower _)
    (by block_eq)

/-- A change of Z adds combinations of the right columns to the left columns. -/
theorem Suitable.change_z (h : Suitable N Y Z) (h' : Suitable N Y Z') (m : Matrix τ ι Series) :
    Chain (doubling N Y Z) (fromCols m 0) (doubling N Y Z') (fromCols m 0) :=
  chain_col _ h.presentation h'.presentation (.blocks .zero .zero (h'.z_polys.sub h.z_polys) .zero) (separated_lower _)
    (by block_eq)
    (by simp [fromCols_mul_fromBlocks, fromCols_add])

/-- The map v ↦ (v, 0) is well defined on D(N), because (I - Y, I) N_{Y,Z} = (N, 0). -/
theorem Suitable.change_mark (h : Suitable N Y Z) (c : m ≡ m' [ROWS N]) :
    Chain (doubling N Y Z) (fromCols m 0) (doubling N Y Z) (fromCols m' 0) := by
  obtain ⟨w, hw, rfl⟩ := c
  refine .congr h.presentation ⟨fromCols (w * (1 - Y)) w, ?_, ?_⟩
  · rintro s (i | i); exacts [hw.mul (MatrixIn.one.sub h.y_polys) s i, hw s i]
  · simp only [doubling, fromCols_mul_fromBlocks, fromCols_add, Matrix.mul_assoc, ← Matrix.mul_add]; simp

/-- **A move on N is a move on N_{Y,Z}**, on the lower rows or on the left columns. So it is a conjugacy, although
neither `N` nor `N'` need be a graph. -/
theorem Suitable.move (h : Suitable N Y Z) (h' : Suitable N' Y Z) (hl : DifferByMove N N' Q) (m : Matrix τ ι Series) :
    Chain (doubling N Y Z) (fromCols m 0) (doubling N' Y Z) (fromCols (m * Q) 0) := by
  have := h.y_polys; have := h.z_polys
  obtain ⟨x, hx, ⟨s, hs⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hl
  · rw [Matrix.mul_one]
    refine chain_row (fromBlocks 0 0 (x * (1 - Y)) x) h.presentation h'.presentation (by mem)
      ⟨Sum.elim (fun _ => False) s, ?_⟩ (by block_eq)
    rintro (i | i) (j | j) hij
    · exact absurd rfl hij
    · exact absurd rfl hij
    · obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hij
      exact ⟨(hs i k (left_ne_zero_of_mul hk)).1, id⟩
    · exact hs i j hij
  · refine chain_col (fromBlocks x 0 ((1 - Z) * x) 0) h.presentation h'.presentation (by mem)
      ⟨Sum.elim s fun _ => True, ?_⟩ (by block_eq)
      (by simp [fromCols_mul_fromBlocks, fromCols_add, Matrix.mul_add])
    rintro (i | i) (j | j) hij
    · exact hs i j hij
    · exact absurd rfl hij
    · obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hij
      exact ⟨trivial, (hs k j (right_ne_zero_of_mul hk)).2⟩
    · exact absurd rfl hij

/-- If N is a graph that contains the edges Z, doubling changes nothing: let Y and then Z be 0, and remove the second
copies. -/
theorem Suitable.chain_to_presentation (h : Suitable N Y Z) (h' : Suitable N 0 Z) (hN : Presentation N)
    (m : Matrix τ ι Series) : Chain (doubling N Y Z) (fromCols m 0) N m := by
  have h0 : Suitable N 0 0 := ⟨h.mem, h.acyclic, h'.y, h'.y, by simpa using hN.nonneg⟩
  have e : doubling N 0 0 = fromBlocks 1 (-1) (N - 1) 1 := by simp [doubling]
  refine ((h.change_y h' m).trans (h'.change_z h0 m)).trans ?_
  have z := h0.presentation
  rw [e] at z ⊢
  have c := (z.schur m).2
  rwa [show 1 - -1 * (N - 1) = N by noncomm_ring] at c

/-- If N has no edges of length 0, one column move removes those of N_{Y,Z}. -/
theorem Suitable.plain (h : Suitable N Y Z) (h0 : ∀ i j, constantCoeff ((1 - N) i j) = 0) (m : Matrix τ ι Series) :
    Plain (doubling N Y Z * fromBlocks 1 1 0 1) ∧
    Chain (doubling N Y Z) (fromCols m 0) (doubling N Y Z * fromBlocks 1 1 0 1) (fromCols m m) := by
  have := h.y_polys; have := h.z_polys; have := h.mem
  have polynomial : MatrixIn polys ((1 - Y) * (1 - Z) - N) := by mem
  have hT (i j : ι) : Edges (((1 - Y) * (1 - Z) - N) i j) := ⟨polynomial i j, h.nonneg i j, by
    rw [show (1 - Y) * (1 - Z) - N = 1 - N + (Y * Z - Y - Z) by noncomm_ring, Matrix.add_apply, map_add, h0]
    simp [Matrix.mul_apply, fun i j => (h.y i j).const, (h.z i j).const]⟩
  have plain : Plain (doubling N Y Z * fromBlocks 1 1 0 1) := plain_of_edges (by
    rw [show 1 - doubling N Y Z * fromBlocks 1 1 0 1 =
      fromBlocks Z Z ((1 - Y) * (1 - Z) - N) ((1 - Y) * (1 - Z) - N + Y) by
      rw [doubling, fromBlocks_multiply, one_sub_blocks]; block_eq]
    rintro (i | i) (j | j); exacts [h.z i j, h.z i j, hT i j, (hT i j).add (h.y i j)])
  exact ⟨plain, chain_col _ h.presentation plain.presentation (by mem) (separated_upper (1 : SeriesMatrix ι))
    (by block_eq)
    (by simp [fromCols_mul_fromBlocks, fromCols_add])⟩

/-- Multiplying N on the left multiplies N_{Y,Z} on the left. -/
theorem doubling_mul (P : SeriesMatrix ι) :
    doubling (P * N) Y Z = (1 + fromBlocks 0 0 ((P - 1) * (1 - Y)) 0) * pad .inr P * doubling N Y Z := by
  rw [pad_inr, ← fromBlocks_one]; block_eq

end
end ShiftConjugacy.Signed
