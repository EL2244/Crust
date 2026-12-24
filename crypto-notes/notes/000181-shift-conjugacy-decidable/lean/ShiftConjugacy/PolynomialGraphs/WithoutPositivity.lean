import ShiftConjugacy.PolynomialGraphs.Chains
/-!
Elimination that may go negative. Two marked matrices are related if, once isolated vertices are added, polynomial words
on the left and on the right take one to the other. This is an equivalence relation, and it is to shift equivalence what
chains are to conjugacy.
-/
namespace ShiftConjugacy
open PowerSeries Matrix
variable {τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {N N' N'' : SeriesMatrix ι} {m n n' : Matrix τ ι Series} {M : SeriesMatrix κ} {m' : Matrix τ κ Series}
  {K : SeriesMatrix μ} {m'' : Matrix τ μ Series}

/-- N' = P N Q as marked matrices, for polynomial words P and Q. -/
def WordsTake (N : SeriesMatrix ι) (m : Matrix τ ι Series) (N' : SeriesMatrix ι) (n : Matrix τ ι Series) : Prop :=
  ∃ P Q : SeriesMatrix ι, Word polys P ∧ Word polys Q ∧ N' = P * N * Q ∧ m * Q ≡ n [ROWS N']

theorem SameModRows.wordsTake (h : m ≡ n [ROWS N]) : WordsTake N m N n :=
  ⟨1, 1, .one, .one, by simp, by rwa [Matrix.mul_one]⟩

theorem WordsTake.symm (h : WordsTake N m N' n) : WordsTake N' n N m := by
  obtain ⟨P, Q, hP, hQ, e, h⟩ := h
  have e' : N = P⁻¹ * N' * Q⁻¹ := by rw [e, ← mul_assoc, hQ.mul_inv_cancel_right, ← mul_assoc, hP.inv_mul, one_mul]
  exact ⟨_, _, hP.inv, hQ.inv, e', by simpa only [← e', hQ.mul_inv_cancel_right] using h.symm.words hP.inv Q⁻¹⟩

theorem WordsTake.trans (h : WordsTake N m N' n) (h' : WordsTake N' n N'' n') : WordsTake N m N'' n' := by
  obtain ⟨P, Q, hP, hQ, e, h⟩ := h
  obtain ⟨P', Q', hP', hQ', rfl, h'⟩ := h'
  exact ⟨_, _, hP'.mul hP, hQ.mul hQ',
    by simp only [e, mul_assoc], by rw [← Matrix.mul_assoc]; exact (h.words hP' Q').trans h'⟩

theorem WordsTake.pad (h : WordsTake N m N' n) (e : ι ↪ κ) :
    WordsTake (pad e N) (padCols e m) (pad e N') (padCols e n) := by
  obtain ⟨P, Q, hP, hQ, eq, h⟩ := h
  exact ⟨_, _, hP.pad e, hQ.pad e, by rw [eq, pad_mul, pad_mul], by rw [padCols_mul_pad]; exact h.pad e⟩

/-- The same, after isolated vertices are added. Nothing is asked of the signs. -/
def RelatedByWords (N : SeriesMatrix ι) (m : Matrix τ ι Series) (M : SeriesMatrix κ) (m' : Matrix τ κ Series) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (e : ι ↪ ν) (e' : κ ↪ ν),
    WordsTake (pad e N) (padCols e m) (pad e' M) (padCols e' m')

theorem WordsTake.related (h : WordsTake N m N' n) : RelatedByWords N m N' n :=
  ⟨ι, ‹_›, ‹_›, .refl _, .refl _, by simpa using h⟩

theorem RelatedByWords.symm : RelatedByWords N m M m' → RelatedByWords M m' N m :=
  fun ⟨ν, _, _, e, e', h⟩ => ⟨ν, _, _, e', e, h.symm⟩

/-- Two ways of adding isolated vertices have a common extension. -/
theorem amalgam (e : ι ↪ κ) (e' : ι ↪ μ) : ∃ g : μ ↪ κ ⊕ μ, e'.trans g = e.trans .inl := by
  refine ⟨⟨Function.extend e' (Sum.inl ∘ e) Sum.inr, fun k l => ?_⟩, ?_⟩
  · rcases in_or_out e' k with ⟨i, rfl⟩ | hk <;> rcases in_or_out e' l with ⟨j, rfl⟩ | hl <;>
      simp [e'.injective.extend_apply, Function.extend_apply', *]
  · ext i; exact e'.injective.extend_apply _ _ i

theorem RelatedByWords.trans (h : RelatedByWords N m M m') (h' : RelatedByWords M m' K m'') :
    RelatedByWords N m K m'' := by
  obtain ⟨ν, _, _, e, e', h⟩ := h
  obtain ⟨ν', _, _, f, f', h'⟩ := h'
  obtain ⟨g, hg⟩ := amalgam e' f
  have h := h.pad (.inl : ν ↪ ν ⊕ ν')
  have h' := h'.pad g
  simp only [pad_pad, padCols_padCols, hg] at h h'
  exact ⟨ν ⊕ ν', _, _, _, _, h.trans h'⟩

/-- A chain is such an elimination. -/
theorem Chain.related (h : Chain N m M m') : RelatedByWords N m M m' := by
  induction h with
  | row _ _ hx hs => exact WordsTake.related ⟨_, 1, hs.word hx, .one, (mul_one _).symm, .of_eq (Matrix.mul_one _)⟩
  | col _ _ hx hs => exact WordsTake.related ⟨1, _, .one, hs.word hx, by rw [one_mul], .refl _⟩
  | @pad _ κ _ _ _ _ _ _ e =>
    exact ⟨κ, ‹_›, ‹_›, e, .refl _, by rw [pad_refl, padCols_refl]; exact (SameModRows.refl _).wordsTake⟩
  | congr _ h => exact h.wordsTake.related
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

end ShiftConjugacy
