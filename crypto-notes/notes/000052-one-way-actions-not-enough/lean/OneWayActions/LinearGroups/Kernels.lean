import OneWayActions.LinearGroups.RandomMatrices

/-!
# A random kernel is a random row space

The kernel of a random matrix with `m - k` rows is, for our purposes, the span of `k` random vectors. So the square
matrices whose rows lie in one random kernel, and whose columns lie in another, are the matrices `Bᵀ X A` for random `A`
and `B` with `k` rows.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open Matrix

variable {E : Type} [Field E] {m k ρ g : ℕ}

/-- If the rows of `A` fill the kernel of `W`, then any rows in that kernel are combinations of them. -/
theorem exists_eq_mul_of_orthogonal {W : Matrix (Fin ρ) (Fin m) E} {A : Matrix (Fin k) (Fin m) E} (orthogonal : W * Aᵀ = 0)
    (ranks : W.rank + A.rank = m) {x : Matrix (Fin m) (Fin m) E} (h : W * xᵀ = 0) :
    ∃ X : Matrix (Fin m) (Fin k) E, x = X * A := by
  have inKernel {r : ℕ} {y : Matrix (Fin m) (Fin r) E} (zero : W * y = 0) :
      LinearMap.range y.mulVecLin ≤ LinearMap.ker W.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    simp [zero]
  have fills : LinearMap.range Aᵀ.mulVecLin = LinearMap.ker W.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (inKernel orthogonal) ((rank_transpose A).trans ?_)
    rw [finrank_ker_mulVecLin, Fintype.card_fin]
    omega
  obtain ⟨X, eq⟩ := range_mulVecLin_le_iff.1 ((inKernel h).trans fills.ge)
  exact ⟨Xᵀ, by simpa using congrArg transpose eq⟩

/-- A matrix whose rows are combinations of those of `A`, and whose columns are combinations of the rows of `B`, has the form
`Bᵀ X A`. -/
theorem exists_eq_transpose_mul_mul {x : Matrix (Fin m) (Fin m) E} {A B : Matrix (Fin k) (Fin m) E}
    {Y Y' : Matrix (Fin m) (Fin k) E} (rows : x = Y * A) (columns : xᵀ = Y' * B) :
    ∃ X : Matrix (Fin k) (Fin k) E, x = Bᵀ * X * A := by
  obtain ⟨G, inverse⟩ := exists_mul_mul_eq_self x
  refine ⟨Y'ᵀ * G * Y, ?_⟩
  calc x = (Y' * B)ᵀ * G * (Y * A) := by rw [← rows, ← columns, transpose_transpose, inverse]
    _ = Bᵀ * (Y'ᵀ * G * Y) * A := by simp only [transpose_mul, Matrix.mul_assoc]

variable [Fintype E]

variable (E) in
/-- Two independent uniform matrices with `k` rows and `m` columns. -/
abbrev twoMatrices (k m : ℕ) : Law (Matrix (Fin k) (Fin m) E × Matrix (Fin k) (Fin m) E) := (unif _).prod (unif _)

variable (Γ : Matrix (Fin m) (Fin m) E → Prop)

/-- A random kernel is hardly likelier than a random row space to contain the rows of a member of `Γ`. -/
theorem pr_rows_in_kernel_le (sum : ρ + k = m) (hρ : g ≤ ρ) (hk : g ≤ k) :
    ((unif (Matrix (Fin ρ) (Fin m) E)).pr fun W => ∃ x, Γ x ∧ W * xᵀ = 0) ≤
      ((unif (Matrix (Fin k) (Fin m) E)).pr fun A => ∃ x, Γ x ∧ ∃ X : Matrix (Fin m) (Fin k) E, x = X * A) + 2 / 2 ^ g := by
  refine (pr_le_pr_exists_partner (0 : Matrix (Fin ρ) (Fin k) E) _ (g := g) (by simp [sum]) (by simp; omega)
    (by simp; omega)).trans (add_le_add (Law.pr_mono _ ?_) le_rfl)
  rintro A ⟨W, ⟨x, mem, zero⟩, orthogonal, fullW, fullA⟩
  exact ⟨x, mem, exists_eq_mul_of_orthogonal orthogonal (by simp [fullW, fullA, sum]) zero⟩

/-- The same for rows and columns together. We replace first one kernel by a row space, and then the other. -/
theorem pr_in_kernels_le (sum : ρ + k = m) (hρ : g ≤ ρ) (hk : g ≤ k) :
    ((twoMatrices E ρ m).pr fun W => ∃ x, Γ x ∧ W.1 * xᵀ = 0 ∧ W.2 * x = 0) ≤
      ((twoMatrices E k m).pr fun (A, B) => ∃ X : Matrix (Fin k) (Fin k) E, Γ (Bᵀ * X * A)) + 2 / 2 ^ g + 2 / 2 ^ g := by
  set Halfway := fun (A : Matrix (Fin k) (Fin m) E) (W : Matrix (Fin ρ) (Fin m) E) =>
    ∃ x, (Γ x ∧ W * x = 0) ∧ ∃ X : Matrix (Fin m) (Fin k) E, x = X * A
  have rows (W₂ : Matrix (Fin ρ) (Fin m) E) :
      ((unif (Matrix (Fin ρ) (Fin m) E)).pr fun W₁ => ∃ x, Γ x ∧ W₁ * xᵀ = 0 ∧ W₂ * x = 0) ≤
        (unif _).pr (Halfway · W₂) + 2 / 2 ^ g :=
    le_trans (Law.pr_mono _ fun _ ⟨x, mem, h₁, h₂⟩ => ⟨x, ⟨mem, h₂⟩, h₁⟩) (pr_rows_in_kernel_le _ sum hρ hk)
  have columns (A : Matrix (Fin k) (Fin m) E) : (unif _).pr (Halfway A) ≤
      ((unif (Matrix (Fin k) (Fin m) E)).pr fun B => ∃ X : Matrix (Fin k) (Fin k) E, Γ (Bᵀ * X * A)) + 2 / 2 ^ g := by
    refine le_trans (Law.pr_mono _ fun _ ⟨x, ⟨mem, zero⟩, form⟩ => ⟨xᵀ, ⟨mem, form⟩, zero⟩)
      ((pr_rows_in_kernel_le (fun y => Γ yᵀ ∧ ∃ X : Matrix (Fin m) (Fin k) E, yᵀ = X * A) sum hρ hk).trans
        (add_le_add (Law.pr_mono _ ?_) le_rfl))
    rintro B ⟨y, ⟨mem, _, rows⟩, _, columns⟩
    obtain ⟨X, form⟩ := exists_eq_transpose_mul_mul rows columns
    exact ⟨X, form ▸ mem⟩
  rw [Law.pr_prod', Law.pr_prod]
  calc _ ≤ (unif _).ex fun W => (unif _).pr (Halfway · W) + 2 / 2 ^ g := Law.ex_mono _ rows
    _ = ((unif _).ex fun A => (unif _).pr (Halfway A)) + 2 / 2 ^ g := by
      rw [Law.ex_add, Law.ex_const]
      exact congrArg (· + _) (Law.ex_comm _ _ _)
    _ ≤ _ := add_le_add ((Law.ex_mono _ columns).trans_eq (by rw [Law.ex_add, Law.ex_const])) le_rfl

end OneWayActions.LinearGroups
