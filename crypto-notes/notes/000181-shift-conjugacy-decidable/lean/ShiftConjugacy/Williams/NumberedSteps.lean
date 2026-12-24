import ShiftConjugacy.Equivalences
/-!
# Williams' two relations in matrix form

The definitions use numbered vertices and entries in ℕ, and the proofs use any finite sets of vertices and entries in ℤ.
The two agree.
-/
namespace ShiftConjugacy
open Matrix

/-- An integer matrix with numbered rows and columns. -/
abbrev IntMat (n m : ℕ) := Matrix (Fin n) (Fin m) ℤ

/-- The vertices of all the graphs in a sequence of steps can be numbered. -/
theorem Steps.numbered_induction {P : ℤ → Prop} {motive : ∀ n m, IntMat n n → IntMat m m → IntMat n m → Prop}
    {n m : ℕ} {A : IntMat n n} {B : IntMat m m} {R : IntMat n m} (h : Steps P A B R)
    (step : ∀ {n m} (R : IntMat n m) (S : IntMat m n), (∀ i j, P (R i j)) → (∀ i j, P (S i j)) →
      motive n m (R * S) (S * R) R)
    (trans : ∀ {n m l A B C R R'}, motive n m A B R → motive m l B C R' → motive n l A C (R * R')) :
    motive n m A B R := by
  suffices ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
      {R}, Steps P A B R → ∀ {n m} (f : Fin n ≃ ι) (g : Fin m ≃ κ),
      motive n m (A.submatrix f f) (B.submatrix g g) (R.submatrix f g) from
    this h (.refl _) (.refl _)
  intro ι κ _ _ _ _ A B R h
  induction h with
  | step S hR hS hA hB =>
    intro n m f g
    rw [← hA, ← hB, ← submatrix_mul_equiv _ S f g f, ← submatrix_mul_equiv S _ g f g]
    exact step _ _ (fun _ _ => hR _ _) fun _ _ => hS _ _
  | @trans _ κ _ _ _ _ _ _ _ _ _ _ R R' _ _ ih ih' =>
    intro n m f g
    rw [← submatrix_mul_equiv R R' f (Fintype.equivFin κ).symm g]
    exact trans (ih f _) (ih' _ g)

theorem strongShiftEquivalent_iff {n m : ℕ} {A : Mat n} {B : Mat m} :
    StrongShiftEquivalent A B ↔ ∃ R, PositiveSteps (toInt A) (toInt B) R := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => ?_⟩
  · induction h with
    | step R S =>
      exact ⟨_, .step (toInt S) (nonneg_toInt R) (nonneg_toInt S) (toInt_mul R S).symm (toInt_mul S R).symm⟩
    | trans _ _ ih ih' => exact ⟨_, Steps.trans ih.choose_spec ih'.choose_spec⟩
  · refine Steps.numbered_induction (motive := fun _ _ A B _ => StrongShiftEquivalent (toNat A) (toNat B)) h
      (fun R S hR hS => ?_) .trans
    obtain ⟨R, rfl⟩ := Nonneg.exists_nat hR
    obtain ⟨S, rfl⟩ := Nonneg.exists_nat hS
    simpa only [← toInt_mul, toNat_toInt] using StrongShiftEquivalent.step R S

theorem shiftEquivalent_iff {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℕ} {B : Matrix κ κ ℕ} : ShiftEquivalent A B ↔ ∃ R, IsPositiveEquivalence (toInt A) (toInt B) R := by
  simp only [ShiftEquivalent, ← toInt_injective.eq_iff, toInt_mul, toInt_pow]
  refine ⟨fun ⟨l, R, S, _, AR, SA, RS, SR⟩ => ⟨_, _, l, ⟨AR, SA.symm, RS, SR⟩, nonneg_toInt R, nonneg_toInt S⟩, ?_⟩
  -- Multiply by A and B, to make the lag positive.
  rintro ⟨R, S, l, e, hR, hS⟩
  obtain ⟨R', eR⟩ := (((nonneg_toInt A).pow 1).mul hR).exists_nat
  obtain ⟨S', eS⟩ := (((nonneg_toInt B).pow 1).mul hS).exists_nat
  replace e := e.delay 1 1
  rw [eR, eS] at e
  exact ⟨_, R', S', by omega, e.AR, e.BS.symm, e.RS, e.SR⟩

end ShiftConjugacy
