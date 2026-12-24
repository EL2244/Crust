import SearchToDecision.Labels.Correlation
import SearchToDecision.Codes.ExtraColumns
import SearchToDecision.Circuits.RowReduction
import SearchToDecision.Invariants.Basic

/-!
# Subtraction

A longer code has two blocks of extra columns, `a` and `b`. Its *subtracted code* consists of the words with `x_a = x_b`, with
these columns deleted (Section 6.2). More generally, each matrix `Δ` selects the subcode with `x_a = x_b Δ`.

If a monomial map first brings other columns into the positions `b`, the subtracted code is a different one, and the two are only
weakly correlated. This is the first paragraph of the proof of Lemma 8.1.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

variable {F E ρ ρ' ι : Type} [Field F] [Fintype E]

/-- The columns `W_a - W_b Δ`. The words that vanish on them form the subcode for `Δ`. -/
def constraint (Δ : Matrix E E F) (W : Matrix ρ' ((E ⊕ E) ⊕ ι) F) : Matrix ρ' E F :=
  W.toCols₁.toCols₁ - W.toCols₁.toCols₂ * Δ

theorem constraint_fromCols (Δ : Matrix E E F) (a b : Matrix ρ' E F) (Z : Matrix ρ' ι F) :
    constraint Δ (fromCols (fromCols a b) Z) = a - b * Δ := rfl

theorem constraint_add (Δ : Matrix E E F) (W W' : Matrix ρ' ((E ⊕ E) ⊕ ι) F) :
    constraint Δ (W + W') = constraint Δ W + constraint Δ W' := by
  rw [constraint, constraint, constraint, sub_add_sub_comm, ← Matrix.add_mul]
  rfl

theorem constraint_mul [Fintype ρ'] (Δ : Matrix E E F) (S : Matrix ρ ρ' F) (W : Matrix ρ' ((E ⊕ E) ⊕ ι) F) :
    constraint Δ (S * W) = S * constraint Δ W := by
  rw [constraint, constraint, Matrix.mul_sub, ← Matrix.mul_assoc]
  rfl

theorem mean_constraint [Fintype F] [Fintype ρ'] [Fintype ι] (Δ : Matrix E E F) (f : Matrix ρ' E F → Matrix ρ' ι F → ℝ) :
    𝔼 W : Matrix ρ' ((E ⊕ E) ⊕ ι) F, f (constraint Δ W) W.toCols₂ = 𝔼 P, 𝔼 Z, f P Z := by
  refine (mean_surjective (fun W : Matrix ρ' ((E ⊕ E) ⊕ ι) F => (constraint Δ W, W.toCols₂))
    (fun W W' => Prod.ext (constraint_add Δ W W') rfl) (fun x => ?_) fun x => f x.1 x.2).trans (ex_unif_pair _)
  exact ⟨fromCols (fromCols x.1 0) x.2, Prod.ext (by simp [constraint_fromCols]) rfl⟩

variable [DecidableEq E] [Fintype ρ] [DecidableEq ρ] {y : Matrix ρ ι F → ℝ}

/-- The value of `y` at the subcode for `Δ`. -/
def onSubcode (Δ : Matrix E E F) (y : Matrix ρ ι F → ℝ) (W : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F) : ℝ :=
  shortened y (constraint Δ W) W.toCols₂

variable (E) in
/-- The value of `y` at the subtracted code. The paper writes `gl y`. -/
abbrev subtracted (y : Matrix ρ ι F → ℝ) : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F → ℝ := onSubcode 1 y

theorem onSubcode_of_rank_ne (y : Matrix ρ ι F → ℝ) {Δ : Matrix E E F} {W : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F}
    (dependent : (constraint Δ W).rank ≠ card E) : onSubcode Δ y W = 0 :=
  reduced_of_rank_ne (fun _ A => y A) dependent W.toCols₂

theorem RowInvariant.onSubcode (hy : RowInvariant y) (Δ : Matrix E E F) : RowInvariant (onSubcode Δ y) := fun S W unit =>
  (congrArg (shortened y · _) (constraint_mul Δ S W)).trans (shortened_unit_mul hy unit _ W.toCols₂)

variable [Fintype ι]

theorem onSubcode_pad [DecidableEq ι] (Δ : Matrix E E F) (y : Matrix ρ ι F → ℝ) (g : MonomialMap F ι)
    (W : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F) :
    onSubcode Δ y (W * (g.pad (E ⊕ E)).matrix) = onSubcode Δ (fun Y => y (Y * g.matrix)) W := by
  rw [← fromCols_toCols W, g.fromCols_mul_pad]
  exact shortened_mul y _ W.toCols₂ g.matrix

variable [Fintype F]

/-! ## The value at a subcode is an invariant -/

section
variable [Bits F] {M : Machine F} [M.Fits (E ⊕ ρ)] [M.Fits E] [M.Fits ι] {s : ℝ}

theorem Machine.Estimates.onSubcode (hy : M.Estimates y s) (rows : RowInvariant y) (Δ : Matrix E E F) :
    M.Estimates (onSubcode Δ y) (s + 12) := by
  have input : M.Computes (fun W : Matrix (E ⊕ ρ) ((E ⊕ E) ⊕ ι) F => W) 0 := .id
  have columns := input.toCols₁.toCols₁.sub (input.toCols₁.toCols₂.mul (.const Δ))
  exact (hy.shortened rows columns input.toCols₂).mono (by linarith)

theorem Machine.Invariant.onSubcode [DecidableEq ι] {B : Finset ι} (hy : M.Invariant y B s) (Δ : Matrix E E F) :
    M.Invariant (onSubcode Δ y) (withExtra (E ⊕ E) B) (s + 12) :=
  ⟨hy.estimates.onSubcode hy.rows Δ, hy.rows.onSubcode Δ, marked_withExtra fun P g hg Z =>
    (shortened_mul y (constraint Δ (fromCols P Z)) Z g.matrix).trans (congrArg (shortened · _ _) (funext (hy.marked g hg)))⟩

end

/-! ## Its distribution -/

/-- The subcode is a uniform code, except in the rare case that the constraints are dependent. -/
theorem mean_comp_onSubcode (hy : RowInvariant y) (Δ : Matrix E E F) (φ : ℝ → ℝ) (zero : φ 0 = 0) :
    𝔼 W, φ (onSubcode Δ y W) = (1 - ℙ[P : Matrix (E ⊕ ρ) E F, P.rank ≠ card E]) * 𝔼 Y, φ (y Y) := by
  have given (P : Matrix (E ⊕ ρ) E F) :
      𝔼 Z : Matrix (E ⊕ ρ) ι F, φ (shortened y P Z) = if P.rank ≠ card E then 0 else 𝔼 Y, φ (y Y) := by
    by_cases full : P.rank = card E
    · rw [mean_comp_shortened hy full, ite_eq_right (not_not.2 full)]
    · simp only [shortened, reduced_of_rank_ne _ full, zero, Law.ex_const, ite_eq_left (show P.rank ≠ card E from full)]
  refine (mean_constraint Δ fun P Z => φ (shortened y P Z)).trans ((Law.ex_congr _ given).trans ?_)
  rw [Law.ex_ite, mul_zero, zero_add]

/-! ## Two different subtractions -/

/-- `g` fixes the columns `a`, and brings ordinary columns into all the positions `b`. -/
structure MonomialMap.ChangesSubtraction (g : MonomialMap F ((E ⊕ E) ⊕ ι)) : Prop where
  fixes : ∀ i, g.perm (.inl (.inl i)) = .inl (.inl i) ∧ g.scalar (.inl (.inl i)) = 1
  moves : ∀ i, ∃ c, g.perm (.inl (.inr i)) = .inr c

/-- **The correlation of two subtracted codes.** Adding the same column to `aᵢ` and `bᵢ` in `W g` does not change its subtracted
code, but it resamples a constraint of `W`. -/
theorem sq_mean_subtracted_mul_le [DecidableEq ι] (hy : RowInvariant y) (bound : ∀ Y, |y Y| ≤ 1)
    {g : MonomialMap F ((E ⊕ E) ⊕ ι)} (hg : g.ChangesSubtraction) :
    (𝔼 W, subtracted E y W * subtracted E y (W * g.matrix)) ^ 2 ≤
      ((𝔼 Y, y Y * T (card E) y Y) + (card F : ℝ) ^ card E / (card F : ℝ) ^ card ρ) * 𝔼 W, subtracted E y W ^ 2 := by
  let both : Matrix E ((E ⊕ E) ⊕ ι) F := fromCols (fromCols 1 1) 0
  obtain ⟨L, image⟩ : ∃ L : Matrix E ((E ⊕ E) ⊕ ι) F, L * g.matrix = both :=
    ⟨both * g⁻¹.matrix, by rw [Matrix.mul_assoc, g.matrix_inv_mul, Matrix.mul_one]⟩
  have entry (r j) : L r (g.perm j) * g.scalar j = both r j := by rw [← image, g.mul_matrix_apply]
  have at_a (r i) : L r (.inl (.inl i)) = (1 : Matrix E E F) r i := by simpa [both, hg.fixes i] using entry r (.inl (.inl i))
  have at_b (r i) : L r (.inl (.inr i)) = 0 := by
    obtain ⟨(j | j) | j, source⟩ := g.perm.surjective (.inl (.inr i))
    · cases (hg.fixes j).1.symm.trans source
    · obtain ⟨c, moved⟩ := hg.moves j
      cases moved.symm.trans source
    · simpa [both, source] using entry r (.inr j)
  have resamples : constraint 1 L = 1 := by
    ext r i
    simp [constraint, at_a, at_b]
  rw [← mean_mul_unit g.isUnit_matrix fun W => subtracted E y W ^ 2]
  refine sq_mean_shortened_mul_le hy bound (constraint 1) toCols₂ (fun W => subtracted E y (W * g.matrix))
    (mean_constraint 1) (fun w : Matrix (E ⊕ ρ) E F => w * L) (fun _ _ => Matrix.add_mul ..) (Matrix.mul_one 1)
    L.toCols₂ (fun W w => by rw [constraint_add, constraint_mul, resamples]) (fun _ _ => rfl) fun W w => ?_
  rw [Matrix.add_mul, Matrix.mul_assoc, image]
  refine congrArg₂ (shortened y) ?_ ?_
  · rw [constraint_add, constraint_mul 1 w, constraint_fromCols, Matrix.mul_one, sub_self, Matrix.mul_zero, add_zero]
  · exact (congrArg (_ + ·) (Matrix.mul_zero w)).trans (add_zero (W * g.matrix).toCols₂)

end SearchToDecision
