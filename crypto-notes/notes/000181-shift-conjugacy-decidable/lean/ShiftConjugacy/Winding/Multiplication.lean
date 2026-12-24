import ShiftConjugacy.Winding.Companion
import ShiftConjugacy.Winding.Triangular
/-!
# The residues of multiplication by a polynomial matrix

Multiplication by P is an equivalence between two companion matrices, and so has residues. They do not depend on the
sizes, once these are large, because the extra levels of a larger companion matrix are dead ends. They add under
products, and they depend only on the map that P induces between the cokernels (`Multiplies.homotopic`).
-/
namespace ShiftConjugacy.Companion
open PowerSeries Matrix Finset Filter SignGyration
noncomputable section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- The vertices of a companion matrix are numbered level by level, so that a larger one continues a smaller one. -/
def byLevel (D : ℕ) (ι : Type) [Fintype ι] : Fin D × ι ≃ Fin (D * Fintype.card ι) :=
  ((Equiv.refl _).prodCongr (numbering ι)).trans finProdFinEquiv

/-- The numbers of the vertices of a companion matrix. -/
def levels (D : ℕ) (ι : Type) [Fintype ι] : Fin D × ι ↪ ℕ := (byLevel D ι).toEmbedding.trans Fin.valEmbedding

variable {D E : ℕ} {N M : SeriesMatrix ι} {N' : SeriesMatrix κ} {N'' : SeriesMatrix μ} {P P₁ : Matrix κ ι Series}
  {P' : Matrix μ κ Series} {v w : ∀ k, ZMod k}

omit [DecidableEq ι] in
theorem levels_apply (p : Fin D × ι) : levels D ι p = number ι p.2 + Fintype.card ι * p.1 := rfl

/-- The lower levels among all the levels. -/
def widen (h : D ≤ E) (ι : Type) : Fin D × ι ↪ Fin E × ι := (Fin.castLEEmb h).prodMap (.refl ι)

omit [Fintype ι] [DecidableEq ι] in
theorem mem_range_widen {h : D ≤ E} {p : Fin E × ι} : p ∈ Set.range (widen h ι) ↔ p.1.1 < D :=
  ⟨fun ⟨q, e⟩ => e ▸ q.1.2, fun lt => ⟨(⟨p.1, lt⟩, p.2), rfl⟩⟩

theorem toeplitz_one (h : D ≤ E) : toeplitz E D (1 : SeriesMatrix ι) = (inclusion (widen h ι))ᵀ := by
  ext p q
  rw [toeplitz, Matrix.one_mul, coeffs, of_apply, coeff_monomials]
  exact if_congr ⟨fun e => Prod.ext (Fin.ext e.2.symm) e.1.symm, fun e => e ▸ ⟨rfl, rfl⟩⟩ rfl rfl

theorem toeplitz_one_self : toeplitz D D (1 : SeriesMatrix ι) = 1 := (toeplitz_one le_rfl).trans transpose_one

theorem degreeLT_one (h : D ≤ E) : DegreeLT E ((1 : SeriesMatrix ι) * monomials D ι) := by
  rw [Matrix.one_mul]; exact degreeLT_monomials h

/-- The levels above the longest edge lead nowhere, so removing them has no residue. -/
theorem hasResidue_lengthen (hN : DegreeLT (D + 1) N) (h : D ≤ E) :
    HasResidue (levels E ι) (levels D ι) (companion E N) (companion D N) (toeplitz E D 1) 0 := by
  induction E, h using Nat.le_induction with
  | base => rw [toeplitz_one_self]; exact .one _ _
  | succ E h ih =>
    have := hasResidue_sinks (B := companion (E + 1) N) (levels (E + 1) ι) (widen E.le_succ ι) fun p hp q => by
      rw [mem_range_widen] at hp
      rw [companion_apply, hN _ _ _ (by omega), neg_zero, ite_eq_right (c := _ ∧ _) (by omega), ite_self]
    rw [← toeplitz_one, show (companion (E + 1) N).submatrix (widen E.le_succ ι) (widen E.le_succ ι) = companion E N by
      ext p q; simp only [submatrix_apply, companion_apply]; rfl] at this
    simpa only [toeplitz_comp _ (.inl (degreeLT_one h)), one_mul, add_zero]
      using HasResidue.trans (b := levels E ι) this ih

/-- Multiplication by P is an equivalence between N and N', with the residues `v`. -/
structure Multiplies (N : SeriesMatrix ι) (N' : SeriesMatrix κ) (P : Matrix κ ι Series) (v : ∀ k, ZMod k) : Prop where
  polynomial : MatrixIn polys P
  large : ∀ᶠ D in atTop, ∀ᶠ E in atTop,
    HasResidue (levels E κ) (levels D ι) (companion E N') (companion D N) (toeplitz E D P) v

namespace Multiplies

theorem unique (h : Multiplies N N' P v) (h' : Multiplies N N' P w) : v = w :=
  let ⟨_, h, h'⟩ := (h.large.and h'.large).exists
  let ⟨_, h, h'⟩ := (h.and h').exists
  h.unique h'

theorem trans (h : Multiplies N N' P v) (h' : Multiplies N' N'' P' w) : Multiplies N N'' (P' * P) (w + v) := by
  refine ⟨h'.polynomial.mul h.polynomial, h.large.mono fun D hD => ?_⟩
  obtain ⟨E, first, second, deg⟩ :=
    (hD.and (h'.large.and (eventually_degreeLT (h.polynomial.mul (polys_monomials (D := D)))))).exists
  exact second.mono fun _ second => toeplitz_comp P' (.inl deg) ▸ second.trans first

/-- One pair of sizes is enough. -/
theorem of_sizes (hN : Normal N) (hN' : Normal N') (hP : MatrixIn polys P) (eq : P * N = N' * atZero P)
    (hD : DegreeLT (D + 1) N) (hE : DegreeLT (E + 1) N') (deg : DegreeLT E (P * monomials D ι))
    (h : HasResidue (levels E κ) (levels D ι) (companion E N') (companion D N) (toeplitz E D P) v) :
    Multiplies N N' P v := by
  refine ⟨hP, (eventually_ge_atTop D).mono fun D' le => ?_⟩
  filter_upwards [eventually_ge_atTop E, eventually_degreeLT (hP.mul (polys_monomials (D := D')))] with E' le' deg'
  refine .cancel ?_ (hasResidue_lengthen hD le) (companion_mul_toeplitz hN hN' eq (hD.mono (by omega)) deg')
  simpa only [toeplitz_comp _ (.inl (degreeLT_one le)), toeplitz_comp _ (.inl deg), Matrix.one_mul,
    Matrix.mul_one, zero_add] using (hasResidue_lengthen hE le').trans h

/-- **Multiples of N' make no difference, and a factor t undoes one shift.** Here `s` is the residue of the shift map of
N'. -/
theorem homotopic (h : Multiplies N N' P v) (h₁ : Multiplies N N' P₁ w) (hN' : Normal N')
    {Y : Matrix κ ι Series} {m d : ℕ}
    (hY : MatrixIn polys Y) (eq : P = (X ^ m : Series) • P₁ + N' * Y) (hd : DegreeLT (d + 1) N') {s : ∀ k, ZMod k}
    (shift : HasResidue (levels d κ) (levels d κ) (companion d N') (companion d N') (companion d N') s) :
    v = w - m • s := by
  obtain ⟨D, large, large₁⟩ := (h.large.and h₁.large).exists
  obtain ⟨K, degY, degP⟩ := ((eventually_degreeLT (hY.mul (polys_monomials (D := D)))).and
    (eventually_degreeLT (h₁.polynomial.mul (polys_monomials (D := D))))).exists
  obtain ⟨E, large, large₁, le⟩ := (large.and (large₁.and (eventually_ge_atTop (K + m + d + 1)))).exists
  have long := hasResidue_lengthen hd (show d ≤ E by omega)
  have shift := HasResidue.cancel (long.equiv.AR ▸ long.trans shift) long rfl
  have sum : toeplitz E D P =
      coeffs E ((X ^ m : Series) • (P₁ * monomials D ι)) + coeffs E (N' * (Y * monomials D ι)) := by
    rw [toeplitz, eq, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
    exact Matrix.ext fun p _ => map_add (coeff p.1.1) ..
  -- After K + m shifts, the factor t^m is gone from the first term, and the second term has died out.
  have same : companion E N' ^ (K + m) * toeplitz E D P = companion E N' ^ K * toeplitz E D P₁ := by
    rw [sum, Matrix.mul_add, pow_add, Matrix.mul_assoc, companion_pow_mul_smul hN'.const degP (by omega), pow_mul_comm,
      Matrix.mul_assoc, companion_pow_mul_multiple hN'.const hd degY (by omega), Matrix.mul_zero, add_zero, toeplitz]
  have residues := (same ▸ (shift.pow (K + m)).trans large).unique ((shift.pow K).trans large₁)
  rw [zero_add, add_smul, add_assoc] at residues
  exact eq_sub_of_add_eq' (add_left_cancel residues)

end Multiplies

/-! ## Vertices that no edge enters -/

/-- N is N' on the vertices `p x`, and no edge enters any other vertex. -/
structure Carries (p : κ ↪ ι) (N' : SeriesMatrix κ) (N : SeriesMatrix ι) : Prop extends Normal N where
  inside : ∀ x y, N (p x) (p y) = N' x y
  outside : ∀ j ∉ Set.range p, ∀ i, N i j = (1 : SeriesMatrix ι) i j

theorem toeplitz_inclusion (p : κ ↪ ι) :
    toeplitz D D (inclusion p) = inclusion ((Function.Embedding.refl (Fin D)).prodMap p) := by
  ext q r
  rw [toeplitz, inclusion_mul, coeffs, of_apply, submatrix_apply, coeff_monomials]
  exact if_congr ⟨fun e => Prod.ext (Fin.ext e.2) e.1, fun e => e ▸ ⟨rfl, rfl⟩⟩ rfl rfl

/-- Forgetting the other vertices only changes the numbering. -/
theorem Carries.multiplies {p : κ ↪ ι} (h : Carries p N' N) (hN' : Normal N') (hD : DegreeLT (D + 1) N) :
    Multiplies N N' (inclusion p)
      (stepClass (levels D κ) (((Function.Embedding.refl _).prodMap p).trans (levels D ι)) 1 (companion D N')) := by
  refine .of_sizes (E := D) h.toNormal hN' (fun _ _ => ite_mem' (one_mem _) (zero_mem _)) ?_ hD
    (fun x y => h.inside x y ▸ hD _ _) (by rw [inclusion_mul]; exact fun _ => degreeLT_monomials le_rfl _) ?_
  · rw [inclusion_mul, show atZero (inclusion p) = inclusion p from Matrix.ext fun _ _ => by simp [atZero, inclusion]]
    refine Matrix.ext fun x j => ?_
    by_cases hj : j ∈ Set.range p
    · obtain ⟨y, rfl⟩ := hj; simp [inclusion, Matrix.mul_apply, h.inside]
    · simp [inclusion, Matrix.mul_apply, h.outside j hj, not_exists.1 hj]
  let e := (Function.Embedding.refl (Fin D)).prodMap p
  have range q : q ∈ Set.range e ↔ q.2 ∈ Set.range p :=
    ⟨fun ⟨r, h⟩ => h ▸ ⟨r.2, rfl⟩, fun ⟨x, h⟩ => ⟨(q.1, x), Prod.ext rfl h⟩⟩
  have := hasResidue_acyclic (B := companion D N) (levels D ι) e (·.1.1) fun r hr q ne => by
    rw [range] at hr ⊢
    rw [companion_apply, h.outside _ hr, Matrix.one_apply] at ne
    by_cases next : q.2 = r.2 ∧ q.1 + 1 = r.1.1
    · exact ⟨next.1 ▸ hr, by omega⟩
    · rw [ite_eq_right next] at ne; split_ifs at ne <;> simp [coeff_one] at ne
  rw [show (companion D N).submatrix e e = companion D N' by
    ext ⟨s, x⟩ ⟨s', y⟩; simp [companion_apply, e, h.inside]] at this
  simpa only [one_mul, Matrix.one_mul, add_zero, toeplitz_inclusion]
    using (HasResidue.renumber (levels D κ) _ _).trans this

theorem Carries.exists_residue {p : κ ↪ ι} (h : Carries p N' N) (hN' : Normal N') :
    ∃ v, Multiplies N N' (inclusion p) v :=
  let ⟨D, deg⟩ := (eventually_degreeLT h.polynomial).exists; ⟨_, h.multiplies hN' (deg.mono D.le_succ)⟩

/-- So the residues of forgetting them do not depend on the edges that leave them. -/
theorem Carries.same_residue {p : κ ↪ ι} (h : Carries p N' N) (hM : Carries p N' M) (hN' : Normal N')
    (hv : Multiplies N N' (inclusion p) v) : Multiplies M N' (inclusion p) v := by
  obtain ⟨D, deg, degM⟩ := ((eventually_degreeLT h.polynomial).and (eventually_degreeLT hM.polynomial)).exists
  rw [hv.unique (h.multiplies hN' (deg.mono D.le_succ))]
  exact hM.multiplies hN' (degM.mono D.le_succ)

end
end ShiftConjugacy.Companion
