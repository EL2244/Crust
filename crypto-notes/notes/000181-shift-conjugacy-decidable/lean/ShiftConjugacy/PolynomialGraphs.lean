import ShiftConjugacy.Periods
import ShiftConjugacy.Obstruction.Wagoner
import ShiftConjugacy.PolynomialGraphs.Moves.Steps
import ShiftConjugacy.PolynomialGraphs.PositiveCone
import ShiftConjugacy.PolynomialGraphs.PeriodicPoints
/-!
# Polynomial graphs (Section 5)

A matrix G ≥ 0 over ℤ[t] is a graph in which a term t^k is an edge of length k, and N = I - G is its presentation. Two
facts frame the problem. Every isomorphism D_A → D_B is induced by elementary operations over ℤ[t] that lead from I - tA
to I - tB. And if the operations pass through presentations only, it is induced by a conjugacy. The whole difficulty is
positivity.

The vocabulary is in `PolynomialGraphs/`: `Presentation`, `Plain` and `Rich` in `Presentations`, `pad` in
`IsolatedVertices`, markings in `Markings`, `Chain` in `Chains`, `RelatedByWords` in `WithoutPositivity`, and
`presentationOf A` = I - tA in `IntegerMatrices`. The shift of a polynomial graph is not defined. Its place is taken by
the strong shift equivalence class of the graph cut into edges of length 1.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Moves
noncomputable section
variable {τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  {N x : SeriesMatrix ι} {m : Matrix τ ι Series} {M : SeriesMatrix κ} {m' : Matrix τ κ Series}
  {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ}

/-! ## Chains are conjugacies -/

/-- **Lemma 5.2. A move between two presentations is a product of recodings and their inverses**, so whatever recodings
keep, the move keeps. The move y = max(x, 0) also gives a graph, and both ends lead to that graph by moves with
non-negative coefficients, y and y - x. -/
theorem move_from_recodings {P : SeriesMatrix ι → Prop} (hP : KeptByRecodings P) (hN : Presentation N)
    (hN' : Presentation ((1 + x) * N)) (hp : MatrixIn polys x) (hs : Separated x) : P N ↔ P ((1 + x) * N) := by
  obtain ⟨s, hs⟩ := hs
  have cut : Cut s x := ⟨hp, hs⟩
  obtain ⟨y, hy⟩ := exists_coeff fun k i j => max (coeff k (x i j)) 0
  have cut_y : Cut s y := cut.mono fun k i j _ => by rw [hy]; omega
  have cut_rest : Cut s (y - x) := cut.mono fun k i j _ => by rw [coeff_sub_apply, hy]; omega
  have nonneg_y : EntriesNonneg y := entriesNonneg_iff.2 fun k i j => by rw [hy]; omega
  have nonneg_rest : EntriesNonneg (y - x) := entriesNonneg_iff.2 fun k i j => by rw [coeff_sub_apply, hy]; omega
  have graph : EntriesNonneg (1 - (1 + y) * N) := entriesNonneg_iff.2 fun k i j => by
    -- We need y ≤ G + yG. The right side is at least 0, and at least G + xG ≥ x.
    have before := entriesNonneg_iff.1 hN.nonneg k i j
    have after := entriesNonneg_iff.1 hN'.nonneg k i j
    have glued := entriesNonneg_iff.1 (nonneg_y.mul hN.nonneg) k i j
    have more := entriesNonneg_iff.1 (nonneg_rest.mul hN.nonneg) k i j
    rw [coeff_move] at after ⊢
    rw [sub_mul, coeff_sub_apply] at more
    rw [hy]; omega
  rw [hP.nonneg_move hN cut_y nonneg_y graph, hP.nonneg_move hN' cut_rest nonneg_rest (by rwa [cut_rest.comp cut]),
    cut_rest.comp cut]

/-- So whatever recodings keep, chains keep. -/
theorem Chain.keeps (I : RecodingInvariant τ) (h : Chain N m M m') (hm : MatrixIn polys m) :
    I.holds N m ↔ I.holds M m' := by
  induction h with
  | @row _ _ _ _ _ m hN hN' hx hs => exact move_from_recodings (P := (I.holds · m)) (fun _ _ => I.row) hN hN' hx hs
  | @col ι _ _ N x m hN hN' hx hs =>
    -- Column moves are row moves on the transpose, and the marking that they give to N' is m N⁻¹ N'.
    have kept : KeptByRecodings fun N' : SeriesMatrix ι =>
        MatrixIn polys (m * N⁻¹ * N'ᵀ) ∧ I.holds N'ᵀ (m * N⁻¹ * N'ᵀ) := by
      intro N' y h
      have h := h.transpose
      simp only [transpose_mul, transpose_add, transpose_one, ← Matrix.mul_assoc,
        ← (Chain.col h.presentation h.col h.polys h.separated).matrixIn]
      exact and_congr_right (I.col h)
    have key := move_from_recodings kept hN.transpose (by simpa using hN'.transpose) hx.transpose hs.transpose
    have back : m * N⁻¹ * N = m := by rw [Matrix.mul_assoc, hN.acyclic.inv_mul, Matrix.mul_one]
    simpa only [transpose_mul, transpose_add, transpose_one, transpose_transpose, ← Matrix.mul_assoc, back, hm,
      hm.mul (MatrixIn.one.add hx), true_and] using key
  | pad e hN => exact I.pad e hN
  | congr _ h => exact ⟨I.congr h, I.congr h.symm⟩
  | symm h ih => exact (ih (h.matrixIn.2 hm)).symm
  | trans h _ ih ih' => exact (ih hm).trans (ih' (h.matrixIn.1 hm))

/-- Chains induce order isomorphisms. -/
theorem Chain.generatesCone [Fintype τ] (h : Chain N m M m') (hm : MatrixIn polys m) :
    GeneratesCone N m → GeneratesCone M m' :=
  (h.keeps (coneInvariant τ) hm).1

/-- A chain from I - tA to a graph gives a strong shift equivalence from A to the graph of its unit steps, which induces
the same isomorphism up to a power of t. -/
theorem Chain.stepsTake {L : Matrix μ μ ℤ} {Z : Matrix κ μ ℤ} (h : Chain (presentationOf A) m M m') (hA : Nonneg A)
    (hm : MatrixIn polys m) (hM : Plain M) (hL : Linearization M L Z) : StepsTake A m L (m' * toSeries Z) := by
  refine (hL.holds_iff hM m').1 ((h.keeps (classOf A m).invariant hm).1
    (((linearization_presentationOf hA).holds_iff (plain_presentationOf hA) m).2 ?_))
  rw [toSeries_one, Matrix.mul_one]
  exact .refl hA

/-- **If a chain from I - tA to I - tB induces v ↦ vR, then so does a strong shift equivalence.** This is (iii) ⇒ (ii)
in Proposition 5.3. -/
theorem realizable_of_chain (hA : Nonneg A) (hB : Nonneg B) (hR : A * R = R * B)
    (h : Chain (presentationOf A) (1 : SeriesMatrix ι) (presentationOf B) (toSeries R)) : RealizableBySteps A B R := by
  obtain ⟨R₀, a, c, steps, same⟩ := h.stepsTake hA .one (plain_presentationOf hB) (linearization_presentationOf hB)
  obtain ⟨k, l, e⟩ := SameModRows.eq_mul_pow (A := B) (R := R₀) (R' := R * B ^ c) (a := a) (b := 0)
    (by simpa [toSeries_mul] using same)
  refine ⟨c + l, ?_⟩
  rw [pow_intertwine hR, pow_add, ← Matrix.mul_assoc, ← e]
  exact Steps.trans steps (.pow hB k)

/-! ## Without positivity, every isomorphism is induced by moves -/

/-- The matrix with blocks I, -R and -Q, I reduces both to I - RQ and to I - QR. -/
theorem related_of_step {R : Matrix ι κ Series} {Q : Matrix κ ι Series} (hR : MatrixIn polys R) (hQ : MatrixIn polys Q)
    (hm : MatrixIn polys m) : RelatedByWords (1 - R * Q) m (1 - Q * R) (m * R) := by
  have left : WordsTake (fromBlocks 1 (-R) (-Q) 1) (fromCols m 0) (pad .inl (1 - R * Q)) (padCols .inl m) :=
    ⟨_, _, word_upper hR, word_lower hQ, by simp [pad_inl, fromBlocks_multiply, sub_eq_add_neg],
      .of_eq (by simp [padCols_inl, fromCols_mul_fromBlocks])⟩
  have right : WordsTake (fromBlocks 1 (-R) (-Q) 1) (fromCols m 0) (pad .inr (1 - Q * R)) (padCols .inr (m * R)) :=
    ⟨_, _, word_lower hQ, word_upper hR, by simp [pad_inr, fromBlocks_multiply, sub_eq_neg_add],
      _, hm.neg.padCols .inl, by simp [pad_inr, padCols_inl, padCols_inr, fromCols_mul_fromBlocks, fromCols_add]⟩
  exact ⟨ι ⊕ κ, _, _, _, _, left.symm.trans right⟩

theorem Steps.related (h : SignedSteps A B R) (hm : MatrixIn polys m) :
    RelatedByWords (presentationOf A) m (presentationOf B) (m * toSeries R) := by
  induction h with
  | step Q _ _ hA hB =>
    rw [← hA, ← hB, presentationOf, presentationOf, toSeries_mul, toSeries_mul, ← Matrix.mul_smul, ← Matrix.smul_mul]
    exact related_of_step (toSeries_polys _) ((toSeries_polys Q).smul X_mem_polys) hm
  | trans _ _ ih ih' =>
    rw [toSeries_mul, ← Matrix.mul_assoc]
    exact (ih hm).trans (ih' (hm.mul (toSeries_polys _)))

/-- **Lemma 5.4. Words over ℤ[t] lead from I - tA to I - tB and induce v ↦ vR.** The paper quotes SK₁(ℤ[t]) = 0. Here R
is factored into steps RS → SR over the integers. -/
theorem IsEquivalence.related (h : IsEquivalence A B R) :
    RelatedByWords (presentationOf A) (1 : SeriesMatrix ι) (presentationOf B) (toSeries R) := by
  obtain ⟨_, _, h⟩ := h
  simpa only [Matrix.one_mul] using (Wagoner.signedSteps h).related MatrixIn.one

/-! ## Periodic points -/

/-- The series `periodicPoints` of I - tA counts the periodic points of X_A. -/
theorem orbits_are_counted (hA : Nonneg A) (k0 : ℕ) : CountsOrbits (periodicPoints (presentationOf A)) (orbits A) k0 :=
  fun k hk _ => by rw [coeff_periodicPoints A hk, trace_pow hA hk]; push_cast; rfl

end
end ShiftConjugacy
