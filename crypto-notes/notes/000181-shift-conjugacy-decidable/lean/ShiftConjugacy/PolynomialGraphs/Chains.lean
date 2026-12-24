import ShiftConjugacy.PolynomialGraphs.Markings
/-!
A *chain* is an elimination that never goes negative: a sequence of moves with a presentation at every step (Section
5.2). It carries a marking along, so it knows the isomorphism that it induces. The class [N] of a marked presentation is
the set of those to which a chain leads. That chains are conjugacies is proved in `PolynomialGraphs`.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset
noncomputable section
variable {τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- `Chain N m M m'`: moves between presentations, and the addition and removal of isolated vertices, lead from `N` to
`M`, and the isomorphism D(N) → D(M) that they induce takes the elements `m` to the elements `m'`. -/
inductive Chain {τ : Type} : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    SeriesMatrix ι → Matrix τ ι Series → SeriesMatrix κ → Matrix τ κ Series → Prop
  | row {ι : Type} [Fintype ι] [DecidableEq ι] {N x : SeriesMatrix ι} {m : Matrix τ ι Series} :
      Presentation N → Presentation ((1 + x) * N) → MatrixIn polys x → Separated x → Chain N m ((1 + x) * N) m
  | col {ι : Type} [Fintype ι] [DecidableEq ι] {N x : SeriesMatrix ι} {m : Matrix τ ι Series} :
      Presentation N → Presentation (N * (1 + x)) → MatrixIn polys x → Separated x →
        Chain N m (N * (1 + x)) (m * (1 + x))
  | pad {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : SeriesMatrix ι}
      {m : Matrix τ ι Series} (e : ι ↪ κ) : Presentation N → Chain N m (pad e N) (padCols e m)
  | congr {ι : Type} [Fintype ι] [DecidableEq ι] {N : SeriesMatrix ι} {m m' : Matrix τ ι Series} :
      Presentation N → m ≡ m' [ROWS N] → Chain N m N m'
  | symm {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : SeriesMatrix ι}
      {m : Matrix τ ι Series} {M : SeriesMatrix κ} {m' : Matrix τ κ Series} : Chain N m M m' → Chain M m' N m
  | trans {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      {N : SeriesMatrix ι} {m : Matrix τ ι Series} {M : SeriesMatrix κ} {m' : Matrix τ κ Series} {K : SeriesMatrix μ}
      {m'' : Matrix τ μ Series} : Chain N m M m' → Chain M m' K m'' → Chain N m K m''

variable {N N' Q : SeriesMatrix ι} {M : SeriesMatrix κ} {K : SeriesMatrix μ} {m n : Matrix τ ι Series}
    {m' : Matrix τ κ Series}

theorem chain_row (x : SeriesMatrix ι) (hN : Presentation N) (hN' : Presentation N') (hx : MatrixIn polys x)
    (hs : Separated x) (h : N' = N + x * N) : Chain N m N' m := by
  rw [← one_add_mul] at h; subst h; exact .row hN hN' hx hs

theorem chain_col (x : SeriesMatrix ι) (hN : Presentation N) (hN' : Presentation N') (hx : MatrixIn polys x)
    (hs : Separated x) (h : N' = N + N * x) (hm : n = m + m * x) : Chain N m N' n := by
  rw [← mul_one_add] at h; subst h hm
  simpa only [Matrix.mul_add m, Matrix.mul_one] using Chain.col (m := m) hN hN' hx hs

/-- Several row moves at once, or several column moves at once. They induce v ↦ vQ. -/
def DifferByMove (N N' Q : SeriesMatrix ι) : Prop :=
  ∃ x, MatrixIn polys x ∧ Separated x ∧ (N' = N + x * N ∧ Q = 1 ∨ N' = N + N * x ∧ Q = 1 + x)

theorem DifferByMove.chain (h : DifferByMove N N' Q) (hN : Presentation N) (hN' : Presentation N')
    (m : Matrix τ ι Series) : Chain N m N' (m * Q) := by
  obtain ⟨x, hx, hs, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := h
  · rw [Matrix.mul_one]; exact chain_row x hN hN' hx hs h
  · exact chain_col x hN hN' hx hs h (by rw [Matrix.mul_add, Matrix.mul_one])

/-- A chain keeps the marking polynomial. -/
theorem Chain.matrixIn (h : Chain N m M m') : MatrixIn polys m ↔ MatrixIn polys m' := by
  induction h with
  | row => rfl
  | col _ _ hx hs =>
    have w : Word polys _ := hs.word hx
    exact ⟨fun h => h.mul w.matrixIn, fun h => by simpa only [w.mul_inv_cancel_right] using h.mul w.inv.matrixIn⟩
  | pad e =>
    exact ⟨fun h => h.padCols e, fun h => by simpa only [padCols_mul_inclusion] using h.mul (matrixIn_inclusion e)⟩
  | congr hN h => exact ⟨h.matrixIn hN.polys, h.symm.matrixIn hN.polys⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-! ## Classes -/

/-- A marked matrix of any size. -/
structure Marked (τ : Type) where
  {ι : Type}
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  matrix : SeriesMatrix ι
  mark : Matrix τ ι Series

attribute [local instance] Marked.fintype Marked.decEq in
/-- The equivalence class [N] of a marked presentation. -/
def chainClass (N : SeriesMatrix ι) (m : Matrix τ ι Series) : Set (Marked τ) := {T | Chain N m T.matrix T.mark}

theorem Chain.class_eq (h : Chain N m M m') : chainClass N m = chainClass M m' :=
  Set.ext fun T => letI := T.fintype; letI := T.decEq; ⟨h.symm.trans, h.trans⟩

theorem chain_of_class_eq (hM : Presentation M) (h : chainClass N m = chainClass M m') : Chain N m M m' :=
  (Set.ext_iff.1 h ⟨M, m'⟩).2 (Chain.congr hM (.refl _))

/-! ## Chains whose isomorphism does not matter -/

/-- Chains carry every marking of `N` to `M`. -/
def CarriesMarkings (N : SeriesMatrix ι) (M : SeriesMatrix κ) : Prop :=
  ∀ (τ : Type) (m : Matrix τ ι Series), MatrixIn polys m → ∃ m', Chain N m M m'

theorem CarriesMarkings.trans (h : CarriesMarkings N M) (h' : CarriesMarkings M K) :
    CarriesMarkings N K := fun τ m hm =>
  let ⟨m', c⟩ := h τ m hm; (h' τ m' (c.matrixIn.1 hm)).imp fun _ => c.trans

/-- Some chain joins the two presentations, and so any marking of either can be carried to the other. -/
def JoinedByChain (N : SeriesMatrix ι) (M : SeriesMatrix κ) : Prop := CarriesMarkings N M ∧ CarriesMarkings M N

theorem JoinedByChain.symm (h : JoinedByChain N M) : JoinedByChain M N := ⟨h.2, h.1⟩

theorem JoinedByChain.trans (h : JoinedByChain N M) (h' : JoinedByChain M K) : JoinedByChain N K :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Chain.joined (h : Chain N m M m') : JoinedByChain N M := by
  induction h with
  | row hN hN' hx hs => exact ⟨fun _ m _ => ⟨m, .row hN hN' hx hs⟩, fun _ m _ => ⟨m, (Chain.row hN hN' hx hs).symm⟩⟩
  | @col _ _ _ _ x _ hN hN' hx hs =>
    have w : Word polys _ := hs.word hx
    exact ⟨fun _ m _ => ⟨_, .col hN hN' hx hs⟩, fun _ m _ => ⟨m * (1 + x)⁻¹, by
      simpa only [w.inv_mul_cancel_right] using (Chain.col (m := m * (1 + x)⁻¹) hN hN' hx hs).symm⟩⟩
  | pad e hN =>
    exact ⟨fun _ m _ => ⟨_, .pad e hN⟩,
      fun _ m hm => ⟨_, ((Chain.pad e hN).trans (.congr (hN.pad e) (sameModRows_padCols e hm))).symm⟩⟩
  | congr hN _ => exact ⟨fun _ m _ => ⟨m, .congr hN (.refl m)⟩, fun _ m _ => ⟨m, .congr hN (.refl m)⟩⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-! ## Renumbering and removing vertices -/

theorem Presentation.submatrix (hN : Presentation N) (e : κ ≃ ι) (m : Matrix τ ι Series) :
    Presentation (N.submatrix e e) ∧ Chain N m (N.submatrix e e) (m.submatrix id e) := by
  simpa only [pad_equiv, padCols_equiv, Equiv.symm_symm] using
    And.intro (hN.pad e.symm.toEmbedding) (Chain.pad (m := m) e.symm.toEmbedding hN)

theorem one_sub_blocks (A : SeriesMatrix ι) (B : Matrix ι κ Series) (C : Matrix κ ι Series) (D : SeriesMatrix κ) :
    1 - fromBlocks A B C D = fromBlocks (1 - A) (-B) (-C) (1 - D) := by
  rw [← fromBlocks_one, blocks_sub, zero_sub, zero_sub]

/-- Vertices without edges among them can be removed. Each edge into them is glued to each edge out. -/
theorem Presentation.schur {B : Matrix ι κ Series} {C : Matrix κ ι Series} (h : Presentation (fromBlocks N B C 1))
    (m : Matrix τ ι Series) : Presentation (N - B * C) ∧ Chain (fromBlocks N B C 1) (fromCols m 0) (N - B * C) m := by
  obtain ⟨polynomial, nonneg, height, down⟩ := id h
  rw [one_sub_blocks] at nonneg down
  obtain ⟨_, _, _, -⟩ := matrixIn_blocks.1 polynomial
  obtain ⟨nonnegN, nonnegB, nonnegC, nonneg₀⟩ := entriesNonneg_blocks.1 nonneg
  obtain ⟨downN, downB, downC, down₀⟩ := descends_blocks.1 down
  have edges : 1 - (N - B * C) = 1 - N + (-B) * (-C) := by simp only [Matrix.neg_mul, Matrix.mul_neg]; abel
  have result : Presentation (N - B * C) :=
    ⟨by mem, edges ▸ nonnegN.add (nonnegB.mul nonnegC), _, edges ▸ downN.add (downB.mul downC)⟩
  -- A row move does the gluing. Then no edge enters these vertices, and a column move isolates them.
  have glued : Presentation (fromBlocks (N - B * C) 0 C 1) := by
    refine ⟨by mem, ?_, height, ?_⟩ <;> rw [one_sub_blocks, neg_zero]
    · exact entriesNonneg_blocks.2 ⟨result.nonneg, .zero, nonnegC, nonneg₀⟩
    · exact descends_blocks.2 ⟨edges ▸ downN.add (downB.mul downC), .zero, downC, down₀⟩
  refine ⟨result, (chain_row _ h glued (by mem) (separated_upper (-B)) ?_).trans <|
    (chain_col _ glued (result.pad .inl) (by mem) (separated_lower (-C)) ?_ ?_).trans (Chain.pad _ result).symm⟩
  all_goals simp [pad_inl, padCols_inl, fromCols_mul_fromBlocks, fromCols_add, fromBlocks_multiply, fromBlocks_add,
    sub_eq_add_neg]

end
end ShiftConjugacy
