import AndGates.Monomial.Windows

/-!
# Odd length (Section 3.4)

Windows of three or four conjugates can be isolated if `n` is odd and the dimension `k` is large enough. Otherwise the
conjugates on the far side of the circle would determine one in `W_0`, and substituting this relation into itself gives a
relation among `k` neighbors.

The paper writes such relations as skew polynomials. We need only which zeros force which others (`Spans`). The highest
and lowest exponents of a relation are then the places at which its interval cannot be shortened.
-/

namespace AndGates.Monomial

variable {L : Type} [Field L] {n k r : ℕ} {C : Submodule L (ℤ → L)} {w : ℤ → L} {a b a' b' : ℤ}

/-- The interval `[a, b)` spans the index 0, and likewise for each rotation: a vector of `C` that is zero on
`x + [a, b)` is zero at `x`. -/
def Spans (C : Submodule L (ℤ → L)) (a b : ℤ) : Prop := ∀ x, ∀ w ∈ C, ZeroOn w (x + a) (x + b) → w x = 0

/-- If an interval does not span 0, then the same is true of every rotation. -/
theorem IsGabidulin.exists_of_not_spans (hC : IsGabidulin n k C) (h : ¬Spans C a b) (x : ℤ) :
    ∃ w ∈ C, w x ≠ 0 ∧ ZeroOn w (x + a) (x + b) := by
  simp only [Spans, not_forall] at h
  obtain ⟨x', w', mem, zeros, nonzero⟩ := h
  obtain ⟨w, mem, same⟩ := hC.rotate w' mem (x' - x)
  exact ⟨w, mem, by simpa [same] using nonzero, fun j _ _ => (same j).2 (zeros _ (by omega) (by omega))⟩

namespace Spans

private theorem lt (h : Spans C a b) (hC : IsGabidulin n k C) (pos : 0 < k) : a < b := by
  obtain ⟨w, mem, nonzero, -⟩ := hC.run_after pos 0
  exact not_le.1 fun _ => nonzero (h 0 w mem fun _ _ _ => by omega)

/-- The highest exponent of a relation. -/
theorem highest (h : Spans C a b) (hC : IsGabidulin n k C) (pos : 0 < k) :
    ∃ ν, a ≤ ν ∧ ν < b ∧ ¬Spans C a ν ∧ Spans C a (ν + 1) := by
  simpa only [not_not] using
    exists_boundary (¬Spans C a ·) (h.lt hC pos).le (fun h => (h.lt hC pos).false) (not_not.2 h)

/-- The lowest exponent of a relation. -/
theorem lowest (h : Spans C a b) (hC : IsGabidulin n k C) (pos : 0 < k) :
    ∃ μ, a ≤ μ ∧ μ < b ∧ Spans C μ b ∧ ¬Spans C (μ + 1) b :=
  exists_boundary (Spans C · b) (h.lt hC pos).le h fun h => (h.lt hC pos).false

/-- If a relation cannot do without the index `p`, then the coefficient of `p` is not zero. So a vector that is nonzero
at `x + p`, and zero on the rest of the rotated interval, is nonzero at `x`. -/
theorem apply_ne_zero (h : Spans C a b) (hC : IsGabidulin n k C) (needed : ¬Spans C a' b') (x p : ℤ) (mem : w ∈ C)
    (nonzero : w (x + p) ≠ 0) (zeros : ZeroOn w (x + a') (x + b'))
    (rest : ∀ j, a ≤ j → j < b → j ≠ p → a' ≤ j ∧ j < b' := by intros; omega) : w x ≠ 0 := by
  obtain ⟨y, hy, yx, yzeros⟩ := hC.exists_of_not_spans needed x
  have forced := h x _ (C.sub_mem hy (C.smul_mem (y (x + p) / w (x + p)) mem)) fun j _ _ => by
    obtain rfl | ne := eq_or_ne j (x + p)
    · simp [nonzero]
    · have := rest (j - x) (by omega) (by omega) (by omega)
      simp [zeros j (by omega) (by omega), yzeros j (by omega) (by omega)]
  exact fun zero => yx (by simpa [zero] using forced)

/-- **Lemma 3.9.** For odd `n` there is no relation with exponents in `[μ, ν]` such that `2 μ`, `2 ν` and `n` lie among `k`
consecutive integers. -/
theorem not_near_half {μ ν : ℤ} (h : Spans C μ (ν + 1)) (hC : IsGabidulin n k C) (pos : 0 < k) (odd : Odd n) :
    ¬(n < 2 * μ + k ∧ 2 * ν < n + k ∧ 2 * ν < 2 * μ + k) := by
  intro near
  rw [Nat.odd_iff] at odd
  -- The square of the relation has the highest exponent `2 g`, which cannot be `n`.
  obtain ⟨g, _, _, needed, h⟩ := h.highest hC pos
  obtain below | above : 2 * g < n ∨ n < 2 * g := by omega
  · obtain ⟨w, mem, nonzero, zeros⟩ := hC.run_before pos n
    exact nonzero ((hC.periodic w mem n 0 (by simp)).trans (h 0 w mem fun j _ _ => h j w mem zeros.mono))
  · obtain ⟨w, mem, nonzero, zeros⟩ := hC.run_before pos (g + g)
    have atTop : w g ≠ 0 := h.apply_ne_zero hC needed g g mem nonzero zeros.mono
    have atZero : w 0 ≠ 0 := h.apply_ne_zero hC needed 0 g mem (by simpa using atTop) fun j _ _ => h j w mem zeros.mono
    exact atZero ((hC.periodic w mem 0 n (by simp)).trans (zeros n (by omega) (by omega)))

end Spans

/-- If `W_0` cannot be isolated, then the interval that holds the remaining windows spans the index 1. For otherwise one
more vector would kill them all. The statement is shifted down by one, so that the index is 0. -/
theorem IsGabidulin.spans_of_not_isolable (hC : IsGabidulin n k C) (hr : 3 ≤ r) (hk : r ≤ k) (no : ¬Isolable n r C) :
    Spans C (k - r) (n + 2 * r - k - 3 + 1) := by
  by_contra free
  obtain ⟨w, mem, nonzero, zeros⟩ := hC.exists_of_not_spans free 1
  obtain ⟨S, covers, -, inner⟩ := Covers.start hC (by omega) hk
  exact no ((covers.mono.step mem (fun h => nonzero (inner ⟨1, by omega⟩ one_pos hr _ h)) zeros).isolable hC hk (by omega))

/-- The core of **Theorem 3.3(i)**. -/
theorem IsGabidulin.isolable_three (hC : IsGabidulin n k C) (odd : Odd n) (large : 2 * n + 13 ≤ 5 * k) :
    Isolable n 3 C := by
  by_contra no
  exact (hC.spans_of_not_isolable le_rfl (by omega) no).not_near_half hC (by omega) odd (by omega)

/-- The core of **Theorem 3.3(ii)**. -/
theorem IsGabidulin.isolable_four (hC : IsGabidulin n k C) (odd : Odd n) (large : n + 11 ≤ 3 * k) (proper : k < n) :
    Isolable n 4 C := by
  by_contra no
  have pos : 0 < k := by omega
  obtain ⟨ν, _, _, topNeeded, upToTop⟩ := (hC.spans_of_not_isolable (by omega) (by omega) no).highest hC pos
  obtain ⟨μ, _, _, relation, bottomNeeded⟩ := upToTop.lowest hC pos
  -- By Lemma 3.9 the two ends of the relation are too far apart to lie in one window.
  have apart : μ + 3 ≤ ν := by have := relation.not_near_half hC pos odd; omega
  -- So the runs that stop at these ends kill all the remaining windows.
  obtain ⟨w, hw, top, low⟩ := hC.run_before pos (2 + ν)
  obtain ⟨w', hw', bottom, high⟩ := hC.run_after pos (1 + μ)
  have w₁ : w 1 = 0 := upToTop 1 w hw low.mono
  have w₂ : w 2 ≠ 0 := upToTop.apply_ne_zero hC topNeeded 2 ν hw top low.mono
  have w'₁ : w' 1 ≠ 0 := relation.apply_ne_zero hC bottomNeeded 1 μ hw' bottom high.mono
  obtain ⟨S, covers, -, inner⟩ := Covers.start (r := 4) hC (by omega) (by omega)
  have third := covers.step (b := 2 + ν) hw (fun h => w₂ (inner 2 (by decide) (by decide) _ h)) low.mono
  have fourth := third.step (b := 1 + μ + k) hw'
    (fun h => w'₁ (apply_eq_zero_of_mem_sup (y := head 4 w) (inner 1 (by decide) (by decide)) w₁ _ h)) high.mono
  exact no (fourth.isolable hC (by omega) (by omega))

end AndGates.Monomial
