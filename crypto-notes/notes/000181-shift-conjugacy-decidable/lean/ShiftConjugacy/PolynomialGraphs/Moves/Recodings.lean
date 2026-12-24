import ShiftConjugacy.PolynomialGraphs.Markings
/-!
A *recoding* glues some edges of a graph to those that follow them, or to those that come before. This file proves the
main step of Lemma 5.2: a move with non-negative coefficients between two graphs is a product of recodings. It is stated
as an induction principle, that whatever recodings keep, the move keeps.
-/
namespace ShiftConjugacy.Moves
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {s : ι → Prop} {N x y : SeriesMatrix ι} {P : SeriesMatrix ι → Prop}

/-- `x` is polynomial and leads from `s` to its complement. -/
def Cut (s : ι → Prop) (x : SeriesMatrix ι) : Prop := MatrixIn polys x ∧ ∀ i j, x i j ≠ 0 → s i ∧ ¬ s j

theorem Cut.mul (hx : Cut s x) (hy : Cut s y) : x * y = 0 := Matrix.ext fun i j => sum_eq_zero fun k _ =>
  by_contra fun h => (hx.2 i k (left_ne_zero_of_mul h)).2 (hy.2 k j (right_ne_zero_of_mul h)).1

theorem Cut.mono (hx : Cut s x) (h : ∀ k i j, coeff k (x i j) = 0 → coeff k (y i j) = 0) : Cut s y :=
  ⟨fun i j => mem_polys.2 ((mem_polys.1 (hx.1 i j)).mono fun k => h k i j),
    fun i j h0 => hx.2 i j fun h1 => h0 (PowerSeries.ext fun k => by simpa [h1] using h k i j)⟩

/-- Moves across the same cut add. -/
theorem Cut.comp (hx : Cut s (x - y)) (hy : Cut s y) (N : SeriesMatrix ι) :
    (1 + (x - y)) * ((1 + y) * N) = (1 + x) * N := by
  rw [← mul_assoc, mul_add, add_mul _ _ y, hx.mul hy]; congr 1; noncomm_ring

theorem entriesNonneg_iff : EntriesNonneg x ↔ ∀ k i j, 0 ≤ coeff k (x i j) :=
  ⟨fun h k i j => coeff_nonneg (h i j) k, fun h i j => nonneg_iff_coeff.2 fun k => h k i j⟩

theorem coeff_sub_apply (x y : SeriesMatrix ι) (k i j) : coeff k ((x - y) i j) = coeff k (x i j) - coeff k (y i j) :=
  map_sub _ _ _

/-- After the row move I + x, the graph G has become G - x + xG. That this is non-negative is the inequality (5.1). -/
theorem coeff_move (x N : SeriesMatrix ι) (k i j) : coeff k ((1 - (1 + x) * N) i j) =
    coeff k ((1 - N) i j) - coeff k (x i j) + coeff k ((x * (1 - N)) i j) := by
  rw [show 1 - (1 + x) * N = 1 - N - x + x * (1 - N) by noncomm_ring, Matrix.add_apply, map_add, coeff_sub_apply]

theorem exists_coeff (f : ℕ → ι → ι → ℤ) : ∃ y : SeriesMatrix ι, ∀ k i j, coeff k (y i j) = f k i j :=
  ⟨of fun i j => PowerSeries.mk fun k => f k i j, fun k i j => by simp⟩

theorem exists_degree (h : MatrixIn polys x) : ∃ K, ∀ k, K ≤ k → ∀ i j, coeff k (x i j) = 0 :=
  eventually_atTop.1 (eventually_all.2 fun i => eventually_all.2 fun j => mem_polys.1 (h i j))

/-- `x` is a set of edges of the graph, none of which can follow another. The row move I + x glues them to the edges
that follow them, and the column move I + x glues them to those that come before. -/
structure Recodable (N x : SeriesMatrix ι) : Prop where
  presentation : Presentation N
  polys : MatrixIn polys x
  separated : Separated x
  nonneg : EntriesNonneg x
  rest : EntriesNonneg (1 - N - x)

theorem Recodable.transpose (h : Recodable N x) : Recodable Nᵀ xᵀ :=
  ⟨h.presentation.transpose, h.polys.transpose, h.separated.transpose, h.nonneg.transpose,
    by simpa using h.rest.transpose⟩

/-- After the recoding by rows, the edges are the other old ones, alone or preceded by an edge of `x`. -/
theorem Recodable.edges_row (h : Recodable N x) : 1 - (1 + x) * N = (1 + x) * (1 - N - x) := by
  rw [← sub_zero (1 - _ * N), ← h.separated.mul_self]; noncomm_ring

theorem Recodable.edges_col (h : Recodable N x) : 1 - N * (1 + x) = (1 - N - x) * (1 + x) := by
  rw [← sub_zero (1 - N * _), ← h.separated.mul_self]; noncomm_ring

/-- A recoding takes a graph to a graph. -/
theorem Recodable.row (h : Recodable N x) : Presentation ((1 + x) * N) := by
  obtain ⟨⟨_, nonneg, height, down⟩, _, -, hx, rest⟩ := h
  have edges : 1 - (1 + x) * N = 1 - N - x + x * (1 - N) := by noncomm_ring
  -- The edges of `x` are edges of the graph, so the same heights serve.
  have down_x : Descends height height x := fun i j hij => by
    have lower := entriesNonneg_iff.1 hx 0 i j
    have upper := entriesNonneg_iff.1 rest 0 i j
    rw [coeff_sub_apply] at upper
    rw [coeff_zero_eq_constantCoeff] at lower upper
    have := down i j hij
    omega
  have down_rest : Descends height height (1 - N - x) := fun i j hij => by
    rw [Matrix.sub_apply, map_sub, down i j hij, down_x i j hij, sub_zero]
  exact ⟨by mem, edges ▸ rest.add (hx.mul nonneg), height, edges ▸ down_rest.add (down_x.mul down)⟩

theorem Recodable.col (h : Recodable N x) : Presentation (N * (1 + x)) := by simpa using h.transpose.row.transpose

/-- A non-negative move that keeps a graph non-negative uses one of its edges. Otherwise x ≤ xG, that is xN ≤ 0, and
multiplying by N⁻¹ ≥ 0 gives x ≤ 0. -/
theorem exists_edge (hN : Presentation N) (hx : EntriesNonneg x) (h : EntriesNonneg (1 - (1 + x) * N)) (h0 : x ≠ 0) :
    ∃ k i j, 0 < coeff k (x i j) ∧ 0 < coeff k ((1 - N) i j) := by
  by_contra! disjoint
  have below : EntriesNonneg (x * (1 - N) - x) := entriesNonneg_iff.2 fun k i j => by
    have after := entriesNonneg_iff.1 h k i j
    have := entriesNonneg_iff.1 (hx.mul hN.nonneg) k i j
    have := disjoint k i j
    rw [coeff_move] at after
    rw [coeff_sub_apply]; omega
  have nonpos := below.mul (hN.acyclic.inv_nonneg hN.nonneg)
  rw [show (x * (1 - N) - x) * N⁻¹ = -(x * (N * N⁻¹)) by noncomm_ring, hN.acyclic.mul_inv, mul_one] at nonpos
  exact h0 (Matrix.ext fun i j => le_antisymm (neg_nonneg.1 (nonpos i j)) (hx i j))

/-- So a first part `y` of the move is a recoding: that of the edges which `x` shares with the graph. -/
theorem exists_recoding (hN : Presentation N) (hc : Cut s x) (hx : EntriesNonneg x)
    (h : EntriesNonneg (1 - (1 + x) * N)) (h0 : x ≠ 0) : ∃ y, Recodable N y ∧
      (∀ k i j, 0 ≤ coeff k (y i j) ∧ coeff k (y i j) ≤ coeff k (x i j)) ∧ ∃ k i j, 0 < coeff k (y i j) := by
  obtain ⟨y, hy⟩ := exists_coeff fun k i j => min (coeff k (x i j)) (coeff k ((1 - N) i j))
  have between (k i j) : 0 ≤ coeff k (y i j) ∧ coeff k (y i j) ≤ coeff k (x i j) := by
    rw [hy]; exact ⟨le_min (coeff_nonneg (hx i j) k) (coeff_nonneg (hN.nonneg i j) k), min_le_left ..⟩
  have cut : Cut s y := hc.mono fun k i j _ => by have := between k i j; omega
  have rest : EntriesNonneg (1 - N - y) := entriesNonneg_iff.2 fun k i j => by rw [coeff_sub_apply, hy]; omega
  obtain ⟨k, i, j, _, _⟩ := exists_edge hN hx h h0
  exact ⟨y, ⟨hN, cut.1, ⟨s, cut.2⟩, entriesNonneg_iff.2 fun k i j => (between k i j).1, rest⟩, between,
    k, i, j, by rw [hy]; omega⟩

/-- `P` is kept by recodings by rows. -/
def KeptByRecodings (P : SeriesMatrix ι → Prop) : Prop :=
  ∀ N x : SeriesMatrix ι, Recodable N x → (P N ↔ P ((1 + x) * N))

/-- **A move with non-negative coefficients is a product of recodings**, by induction on the sum of its coefficients. -/
theorem KeptByRecodings.nonneg_move (hP : KeptByRecodings P) (hN : Presentation N) (hc : Cut s x) (hx : EntriesNonneg x)
    (h : EntriesNonneg (1 - (1 + x) * N)) : P N ↔ P ((1 + x) * N) := by
  obtain ⟨K, degree⟩ := exists_degree hc.1
  induction sum : ∑ a : Fin K × ι × ι, (coeff a.1 (x a.2.1 a.2.2)).toNat using Nat.strong_induction_on
    generalizing N x with | _ n ih => ?_
  by_cases h0 : x = 0
  · rw [h0, add_zero, one_mul]
  obtain ⟨y, recodable, between, k, i, j, pos⟩ := exists_recoding hN hc hx h h0
  -- After the recoding `y`, the move `x - y` is left.
  have zero (k i j) (_ : coeff k (x i j) = 0) : coeff k ((x - y) i j) = 0 := by
    have := between k i j; rw [coeff_sub_apply]; omega
  have nonneg : EntriesNonneg (x - y) := entriesNonneg_iff.2 fun k i j => by
    have := between k i j; rw [coeff_sub_apply]; omega
  have smaller : ∑ a : Fin K × ι × ι, (coeff a.1 ((x - y) a.2.1 a.2.2)).toNat < n := by
    have := between k i j
    have low : k < K := not_le.1 fun high => by have := degree k high i j; omega
    rw [← sum]
    refine sum_lt_sum (fun a _ => ?_) ⟨(⟨k, low⟩, i, j), mem_univ _, ?_⟩
    · have := between a.1 a.2.1 a.2.2
      rw [coeff_sub_apply]; omega
    · change (coeff k ((x - y) i j)).toNat < (coeff k (x i j)).toNat
      rw [coeff_sub_apply]; omega
  have cut : Cut s y := hc.mono fun k i j _ => by have := between k i j; omega
  rw [← (hc.mono zero).comp cut] at h ⊢
  exact (hP N y recodable).trans
    (ih _ smaller recodable.row (hc.mono zero) nonneg h (fun k hk i j => zero k i j (degree k hk i j)) rfl)

/-- A property of marked presentations that is kept by recodings and by adding isolated vertices. -/
structure RecodingInvariant (τ : Type) where
  holds : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], SeriesMatrix ι → Matrix τ ι Series → Prop
  row : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N x : SeriesMatrix ι} {m : Matrix τ ι Series},
    Recodable N x → (holds N m ↔ holds ((1 + x) * N) m)
  col : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N x : SeriesMatrix ι} {m : Matrix τ ι Series},
    Recodable N x → MatrixIn polys m → (holds N m ↔ holds (N * (1 + x)) (m * (1 + x)))
  pad : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : SeriesMatrix ι}
    {m : Matrix τ ι Series} (e : ι ↪ κ), Presentation N → (holds N m ↔ holds (pad e N) (padCols e m))
  congr : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : SeriesMatrix ι} {m m' : Matrix τ ι Series},
    m ≡ m' [ROWS N] → holds N m → holds N m'

end
end ShiftConjugacy.Moves
