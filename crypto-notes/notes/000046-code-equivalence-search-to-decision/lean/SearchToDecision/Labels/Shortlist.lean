import SearchToDecision.Labels.Rigid

/-!
# From candidates to the permutation (Lemma 8.1(a))

Suppose we have a table of candidates for the partner of each column, which rules out all but a small constant fraction of the
pairs. There is no need to narrow it down further. The secret map `Z` satisfies the linear equations `S Y₂ = Y₁ Z`, and the
table says that nearly all of the unknowns are zero. If the code is rigid, the equations then determine `S` up to a scalar, and
comparing the columns of `S Y₂` and `Y₁` gives the permutation.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)
open scoped Finset

variable {F ρ ι : Type} [Field F] [Fintype ρ] [Fintype ι]

/-! ## Tables of candidates -/

/-- The columns `j` and `j'` of the second code have a common candidate. -/
def Rivals (L : ι → ι → Bool) (j j' : ι) : Prop := ∃ i, L i j ∧ L i j'

instance (L : ι → ι → Bool) (j j' : ι) : Decidable (Rivals L j j') := inferInstanceAs (Decidable (∃ _, _))

/-- The table `L` contains the true pairs `(π j, j)`, and at most a fraction `δ` of the pairs of columns are rivals. -/
structure IsShortlist [Nonempty ι] (δ : ℝ) (π : Equiv.Perm ι) (L : ι → ι → Bool) : Prop where
  contains : ∀ j, L (π j) j
  few_rivals : ℙ[x : ι × ι, Rivals L x.1 x.2] ≤ δ

/-- The column `j` has more than `N/g` rivals. Such columns are left out of the equations. -/
def Crowded (g : ℕ) (L : ι → ι → Bool) (j : ι) : Prop := card ι / g < #{j' | Rivals L j j'}

instance (g : ℕ) (L : ι → ι → Bool) (j : ι) : Decidable (Crowded g L j) := inferInstanceAs (Decidable (_ < _))

variable {g : ℕ} {L : ι → ι → Bool} {π : Equiv.Perm ι}

theorem IsShortlist.few_crowded [Nonempty ι] (pos : 0 < g) (short : IsShortlist (1 / g ^ 2) π L) :
    g * #{j | Crowded g L j} ≤ card ι := by
  have g_pos : (0 : ℝ) < g := Nat.cast_pos.2 pos
  have N_pos : (0 : ℝ) < card ι := Nat.cast_pos.2 Fintype.card_pos
  have markov : ℙ[j, Crowded g L j] ≤ 1 / g :=
    calc ℙ[j, Crowded g L j]
        ≤ ℙ[j, 1 / g ≤ ℙ[j', Rivals L j j']] := Law.pr_mono _ fun j crowded => by
          rw [pr_unif, div_le_div_iff₀ g_pos N_pos, one_mul]
          exact_mod_cast ((Nat.div_lt_iff_lt_mul pos).1 crowded).le
      _ ≤ (𝔼 j, ℙ[j', Rivals L j j']) / (1 / g) := Law.pr_ge_le _ (fun _ => Law.pr_nonneg _ _) (by positivity)
      _ ≤ 1 / g ^ 2 / (1 / g) := by grw [← short.few_rivals, pr_unif_prod]
      _ = 1 / g := by field
  rw [pr_unif, div_le_div_iff₀ N_pos g_pos, one_mul, mul_comm] at markov
  exact_mod_cast markov

/-- A matrix that is supported on the candidates of uncrowded columns has sparse rows and columns. -/
theorem sparse_of_supported [DecidableEq F] (contains : ∀ j, L (π j) j) {Z : Matrix ι ι F}
    (support : ∀ i j, Z i (π j) ≠ 0 → L i j ∧ ¬Crowded g L j) : SparseRows g Z ∧ SparseRows g Zᵀ := by
  have low (v : ι → F) (rivals : v ≠ 0 → ∃ j, ¬Crowded g L j ∧ ∀ j', v (π j') ≠ 0 → Rivals L j j') : LowWeight g v := by
    by_cases zero : v = 0
    · simp [LowWeight, zero]
    obtain ⟨j, uncrowded, rivals⟩ := rivals zero
    have weight : hammingNorm (v ∘ π) ≤ #{j' | Rivals L j j'} := by unfold hammingNorm; gcongr; exact rivals _
    grw [LowWeight, ← hammingNorm_comp_equiv π, weight, not_lt.1 uncrowded, Nat.mul_div_le]
  refine ⟨fun i => low _ fun nonzero => ?_, π.surjective.forall.2 fun j => low _ fun nonzero => ?_⟩
  · obtain ⟨j, hj⟩ := π.surjective.exists.1 (Function.ne_iff.1 nonzero)
    exact ⟨j, (support i j hj).2, fun j' hj' => ⟨i, (support i j hj).1, (support i j' hj').1⟩⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 nonzero
    exact ⟨j, (support i j hi).2, fun j' hj' => ⟨π j', (support _ j hj').1, contains j'⟩⟩

/-! ## The linear equations -/

/-- The entries of `Z` outside the table are replaced by zeros. -/
def restrictTo (L : ι → ι → Bool) (Z : Matrix ι ι F) : Matrix ι ι F := of fun i j => if L i j then Z i j else 0

/-- The equations `S Y₂ = Y₁ Z` on the uncrowded columns, with `Z` supported on the table, have a solution in which `S` takes
the column `j` of `Y₂` to the column `i` of `Y₁`. -/
def CanMatch (g : ℕ) (L : ι → ι → Bool) (Y₁ Y₂ : Matrix ρ ι F) (i j : ι) : Prop :=
  ∃ (S : Matrix ρ ρ F) (Z : Matrix ι ι F),
    (∀ r c, ¬Crowded g L c → (S * Y₂) r c = (Y₁ * restrictTo L Z) r c) ∧ ∀ r, (S * Y₂) r j = Y₁ r i

variable {Y Y₁ Y₂ : Matrix ρ ι F} {i j : ι} {h : MonomialMap F ι}

/-- Row operations on the two matrices can be absorbed in `S`. -/
theorem CanMatch.row_operations (S₁ S₂ : Matrix ρ ρ F) (solvable : CanMatch g L Y₁ (S₂ * Y₂) i j) :
    CanMatch g L (S₁ * Y₁) Y₂ i j := by
  obtain ⟨S, Z, equations, matched⟩ := solvable
  refine ⟨S₁ * (S * S₂), Z, fun r c uncrowded => ?_, fun r => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    simp only [equations _ c uncrowded]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    simp only [matched]

variable [DecidableEq ρ] [DecidableEq ι]

/-- A multiple of the secret map solves the equations. -/
theorem canMatch_perm (contains : ∀ j, L (h.perm j) j) (Y : Matrix ρ ι F) (j : ι) :
    CanMatch g L Y (Y * h.matrix) (h.perm j) j := by
  have supported : restrictTo L ((h.scalar j : F)⁻¹ • h.matrix) = (h.scalar j : F)⁻¹ • h.matrix := by
    ext i c
    by_cases same : i = h.perm c <;> simp [restrictTo, MonomialMap.matrix, same, contains]
  refine ⟨(h.scalar j : F)⁻¹ • 1, (h.scalar j : F)⁻¹ • h.matrix, fun r c _ => ?_, fun r => ?_⟩
  · rw [supported, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  · simp [field]

variable [DecidableEq F] [Nonempty ι]

/-- For a rigid code, every solution has a scalar `S`, and so matches only the true pairs. -/
theorem Rigid.eq_of_canMatch (rigid : Rigid g Y) (pos : 0 < g) (short : IsShortlist (1 / g ^ 2) h.perm L)
    (solvable : CanMatch g L Y (Y * h.matrix) i j) : h.perm j = i := by
  obtain ⟨S, Z, equations, matched⟩ := solvable
  let drop (c : ι) : F := if Crowded g L (h.perm.symm c) then 1 else 0
  have few_dropped : LowWeight g drop := by
    rw [LowWeight, ← hammingNorm_comp_equiv h.perm]
    exact (Nat.mul_le_mul_left g (hammingNorm_le_card fun c hc => by simpa [drop] using hc)).trans (short.few_crowded pos)
  obtain ⟨a, rfl⟩ := rigid.scalar S fun a => by
    -- On the uncrowded columns, `S - a` has the effect of `Z h⁻¹ - a`.
    let Z' := restrictTo L Z * h⁻¹.matrix - a • 1
    have sparse := sparse_of_supported (g := g) short.contains (Z := Z' - Z' * diagonal drop) fun i c nonzero => by
      refine ⟨by_contra fun absent => nonzero ?_, fun crowded => nonzero (by simp [drop, crowded])⟩
      have other : i ≠ h.perm c := fun same => absent (same ▸ short.contains c)
      have : Z' i (h.perm c) = 0 := by simp [Z', restrictTo, absent, other]
      simp [this]
    refine ⟨_, sparse.1, sparse.2, drop, few_dropped, Matrix.ext fun r => h.perm.surjective.forall.2 fun c => ?_⟩
    rw [Matrix.mul_sub Y, ← Matrix.mul_assoc Y, Matrix.sub_apply, Matrix.sub_apply, mul_diagonal, mul_diagonal]
    by_cases crowded : Crowded g L c
    · simp [drop, crowded]
    have same : (Y * Z') r (h.perm c) = ((S - a • 1) * Y : Matrix ρ ι F) r (h.perm c) := by
      simp [Z', Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← equations r c crowded]
    rw [same]
  refine (rigid.columns i (h.perm j) (h.scalar j * a) fun r => ?_).symm
  simp [← matched, field]

/-- **Lemma 8.1(a).** Given a shortlist and any generator matrices of a rigid code and its image, the solvable systems are exactly
those of the true pairs. -/
theorem Rigid.canMatch_iff (rigid : Rigid g Y) (pos : 0 < g) (short : IsShortlist (1 / g ^ 2) h.perm L) {S S' : Matrix ρ ρ F}
    (unit : IsUnit S) (unit' : IsUnit S') : CanMatch g L (S * Y) (S' * Y * h.matrix) i j ↔ h.perm j = i := by
  obtain ⟨U, undo⟩ := unit.exists_left_inv
  obtain ⟨U', undo'⟩ := unit'.exists_left_inv
  rw [Matrix.mul_assoc]
  constructor
  · intro solvable
    replace solvable := solvable.row_operations U S'
    rw [← Matrix.mul_assoc, undo, Matrix.one_mul] at solvable
    exact rigid.eq_of_canMatch pos short solvable
  · rintro rfl
    refine .row_operations S U' ?_
    rw [← Matrix.mul_assoc, undo', Matrix.one_mul]
    exact canMatch_perm short.contains Y j

end SearchToDecision
