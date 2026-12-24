import ShiftConjugacy.Winding.Words
/-!
# Companion matrices are linearizations

The companion matrix of a graph is that graph cut into unit steps. So the residues that are computed from companion
matrices are those of the graphs to which a chain leads.
-/
namespace ShiftConjugacy.Companion
open PowerSeries Matrix Finset Filter SignGyration
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {N N' P : SeriesMatrix ι} {D : ℕ} {v : ∀ k, ZMod k}

theorem normal_of_plain (h : Plain N) : Normal N := ⟨h.polys, .trans (Matrix.ext fun i j => by
  rw [atZero_apply, atZero_apply, sub_eq_zero.1 ((map_sub ..).symm.trans (h.const i j))]) atZero_one⟩

/-- An edge climbs through the levels by `M`, and falls back to level 0 by `U`. -/
theorem linearization_companion (h : Plain N) (pos : 0 < D) (deg : DegreeLT D N) :
    Linearization N (companion D N) (inclusion fun i => (⟨0, pos⟩, i)) := by
  have edges (s : ℕ) i j : coeff (s + 1) ((1 - N) i j) = -coeff (s + 1) (N i j) := by
    rw [Matrix.sub_apply, Matrix.one_apply]; split_ifs <;> simp [coeff_one]
  let M : Matrix (Fin D × ι) (Fin D × ι) ℤ := of fun p q => if p.2 = q.2 ∧ p.1 + 1 = q.1.1 then 1 else 0
  let U : Matrix (Fin D × ι) ι ℤ := of fun p j => coeff (p.1 + 1) ((1 - N) p.2 j)
  have power (s : ℕ) p j : (M ^ s * U) p j = coeff (p.1 + s + 1) ((1 - N) p.2 j) := by
    induction s generalizing p with
    | zero => rw [pow_zero, Matrix.one_mul]; rfl
    | succ s ih =>
      rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
      simp only [ih]
      by_cases lt : p.1 + 1 < D
      · rw [Fintype.sum_eq_single (⟨_, lt⟩, p.2) fun q ne =>
          mul_eq_zero_of_left (ite_eq_right fun e => ne (Prod.ext (Fin.ext e.2.symm) e.1.symm)) _]
        simp only [M, of_apply, and_self, ite_true, one_mul, add_assoc, add_comm 1 (s + 1)]
      · rw [edges, deg _ _ _ (by omega)]
        exact sum_eq_zero fun q _ => mul_eq_zero_of_left (ite_eq_right (by omega)) _
  have bit {c : Prop} [Decidable c] : (0 : ℤ) ≤ if c then 1 else 0 := by split_ifs <;> simp
  refine ⟨M, U, fun p => D - p.1, fun _ _ => bit, fun _ _ => bit,
    fun _ _ => coeff_nonneg (h.nonneg _ _) _, fun p q le => ite_eq_right (by beta_reduce at le; omega), ?_, fun s i j => ?_⟩
  · ext p ⟨⟨_ | t, ht⟩, j⟩ <;> simp [-Matrix.sub_apply, companion_apply, M, U, inclusion, Matrix.mul_apply, edges]
  · simp only [Matrix.mul_assoc]
    rw [inclusion_mul, submatrix_apply, power, Nat.zero_add]; rfl

theorem linearization_reindex {L : Matrix κ κ ℤ} {Z : Matrix ι κ ℤ} (h : Linearization N L Z) (e : μ ≃ κ) :
    Linearization N (L.submatrix e e) (Z.submatrix id e) := by
  obtain ⟨M, U, height, hZ, hM, hU, down, rfl, edges⟩ := h
  have power (s : ℕ) : M.submatrix e e ^ s = (M ^ s).submatrix e e := (map_pow (reindexRingEquiv ℤ e.symm) M s).symm
  exact ⟨M.submatrix e e, U.submatrix e id, height ∘ e, fun _ _ => hZ _ _, fun _ _ => hM _ _, fun _ _ => hU _ _,
    fun _ _ => down _ _, rfl, fun s i j => by rw [power, submatrix_mul_equiv, submatrix_mul_equiv, edges]; rfl⟩

/-- Multiplication by P, as an equivalence between two graphs of unit steps with numbered vertices. Since P(0) = I, it
matches the original vertices of the two graphs. -/
theorem Multiplies.exists_linearizations (h : Multiplies N' N P v) (hN : Plain N) (hN' : Plain N') (hP : atZero P = 1) :
    ∃ (n n' : ℕ) (L : Matrix (Fin n) (Fin n) ℤ) (L' : Matrix (Fin n') (Fin n') ℤ) (Z : Matrix ι (Fin n) ℤ)
      (R : Matrix (Fin n) (Fin n') ℤ),
      Linearization N L Z ∧ Linearization N' L' (Z * R) ∧ IsEquivalence L L' R ∧ residue L L' R = v := by
  obtain ⟨D, h, posD, degD⟩ := (h.large.and ((eventually_gt_atTop 0).and (eventually_degreeLT hN'.polys))).exists
  obtain ⟨E, h, posE, degE⟩ := (h.and ((eventually_gt_atTop 0).and (eventually_degreeLT hN.polys))).exists
  have standard D : (byLevel D ι).symm.toEmbedding.trans (levels D ι) = number _ :=
    Function.Embedding.ext fun i => by simp [levels, number_fin]
  have renumberE := hasResidue_sources (B := companion E N) (levels E ι) (byLevel E ι).symm.toEmbedding
    fun j => absurd (Equiv.surjective _ j)
  have renumberD := hasResidue_sinks (B := companion D N') (levels D ι) (byLevel D ι).symm.toEmbedding
    fun j => absurd (Equiv.surjective _ j)
  obtain ⟨equiv, value⟩ := (renumberE.trans h).trans renumberD
  simp only [standard, stepClass_one, zero_add, add_zero] at value
  refine ⟨_, _, _, _, _, _, linearization_reindex (linearization_companion hN posE degE) (byLevel E ι).symm, ?_,
    equiv, value⟩
  convert! linearization_reindex (linearization_companion hN' posD degD) (byLevel D ι).symm using 1
  ext i r
  obtain ⟨⟨⟨t, ht⟩, j⟩, rfl⟩ := (byLevel D ι).surjective r
  have := congrArg constantCoeff (congrFun₂ hP i j)
  rw [atZero_apply, constantCoeff_C] at this
  cases t <;> simp [toeplitz_apply, this] <;> simp [inclusion, Matrix.one_apply]

end ShiftConjugacy.Companion
