import AESIndependence.Word.Scalings

/-!
# One word before the matrix, and the scalings after it

Of the three keys and two layers of S-boxes in a column, the argument keeps only two things: the scalings of all words
after the matrix, which form the torus `D'`, and the inversion in a single word `o` before the matrix. The linear part
`ℓ` of that word's S-box stands between the inversion and the matrix, so the inversion is seen through `ℓ`.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv

variable {F E : Type} [Field F] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℕ}

/-- The torus `D' = M⁻¹ D M`: the scalings of the words after the matrix, seen from before it. -/
def torus (M : (Fin a → F) ≃+ (Fin a → F)) : Subgroup (Perm (Fin a → F)) :=
  after M.toEquiv (each (Fin a) (scalings F))

/-- A permutation `π` acts on word `o` of the column as `ℓ π ℓ⁻¹`. -/
def onWord (o : Fin a) (ℓ : F ≃+ F) : Perm F →* Perm (Fin a → F) :=
  (onPart o).comp (MulAut.conj (ℓ.toEquiv : Perm F)).toMonoidHom

theorem onWord_apply (o : Fin a) (ℓ : F ≃+ F) (π : Perm F) (x : Fin a → F) (j : Fin a) :
    onWord o ℓ π x j = if j = o then ℓ (π (ℓ.symm (x j))) else x j :=
  onPart_apply o _ x j

theorem onWord_add (o : Fin a) (ℓ : F ≃+ F) (π : Perm F) (x : Fin a → F) {v : Fin a → F} (hv : v o = 0) :
    onWord o ℓ π (x + v) = onWord o ℓ π x + v := by
  ext j
  by_cases hj : j = o <;> simp [onWord_apply, hj, hv]

variable [Fintype F]

/-- The paper's operator `Y`. It is inversion between two keys, on the vectors that the scalings fix. These are the only
vectors that inversion is slow to shrink. -/
def slowPart (ρ : OrthRep (Perm F) E) : E →ₗ[ℝ] E := ρ.keyed [inversion F] ∘ₗ ρ.avg (scalings F)

variable (F) in
/-- The paper's `μ₂` is at most `μ`, for every MDS matrix on `a` words: of a bias that the torus fixes, the slow part of
one inversion keeps at most the fraction `μ`. -/
def TorusBound [DecidableEq F] (a t : ℕ) (μ : ℝ) : Prop :=
  ∀ M : (Fin a → F) ≃+ (Fin a → F), IsFieldLinear M → IsMDS M → ∀ (o : Fin a) (ℓ : F ≃+ F) f,
    let ρ := tuples (Fin a → F) t
    ρ.Fixed (translations _) f → ρ.Fixed (torus M) f → ρ.avg (alternatingGroup _) f = 0 →
      ‖slowPart (ρ.comp (onWord o ℓ)) f‖ ≤ μ * ‖f‖

end AESIndependence.InversionColumn
