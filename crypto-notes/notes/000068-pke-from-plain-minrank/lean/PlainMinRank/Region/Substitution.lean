import PlainMinRank.Region.RightFactor

/-!
# Substituting an instance for a factor of the noise (Proposition 15.3)

Take `K + 1` pads whose noise has one left factor `Ψ` and uniform right factors. Substituting the matrices of a MinRank instance
for the right factors multiplies the instance by `Ψ`, and so gives it more rows. The new public matrices look uniform even when
the solution is known, because they are still pads.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix Noise

variable {Ω ι κ R C : Type} [Fintype ι] [Fintype κ] [Fintype R] [Fintype C] {𝒟 : Tests} {ε : ℝ} {π : PublicPart} {K u : ℕ}

theorem pr_dependent_columns (tall : Fintype.card C + u ≤ Fintype.card R) :
    ((unif (Matrix R C F2)).pr fun X => ¬X.rank = Fintype.card C) ≤ 1 / 2 ^ u := by
  have transposed := law_of_onto (fun X : Matrix R C F2 => Xᵀ) fun X => ⟨Xᵀ, rfl⟩
  refine le_trans ?_ ((pr_unif_comp transposed _).trans_le (pr_dependent_rows tall))
  simp only [rank_transpose, le_refl]

namespace Substitution
variable {r D : Type} [Fintype r] [Fintype D] (π) (μ : Law Ω) (P : π.Ω → ι → Matrix R C F2)
  (Y : π.Ω → Ω → Option (Fin K) → Matrix R C F2) (Ψ : π.Ω → Ω → Matrix R κ F2)

/-- The reduction. The pads are `Y i + Ψ Q i`, and the index `none` stands for the noisy codeword. The first rows of the instance
take the place of the `Q i`, and its last rows are multiplied by a uniform matrix `B`. -/
def reduction (A : (Fin K → Matrix (κ ⊕ D) C F2) × Matrix (κ ⊕ D) C F2) :=
  (π.dist.prod (μ.prod (unif (Matrix R D F2 × (ι → F2))))).map fun (x, ω, B, U) =>
    ((π.view x, fun k => Y x ω (some k) + (Ψ x ω).fromCols B * A.1 k), Y x ω none + (Ψ x ω).fromCols B * A.2 + codeword (P x) U)

/-- The instance with more rows, for a given secret and right factor. -/
def taller (s : Fin K → F2) (X : Matrix r C F2) :=
  π.dist.bind fun x => law fun ((Γ, U, L) : (Fin K → Matrix R C F2) × (ι → F2) × Matrix R r F2) =>
    ((π.view x, Γ), codeword Γ s + codeword (P x) U + L * X)

variable {π μ P Y Ψ} (hP : AffineIn π.view P)
  (pads : 𝒟.Fools ε π (μ.prod (unif (Option (Fin K) → Matrix κ C F2))) fun x p i => Y x p.1 i + Ψ x p.1 * p.2 i)
include hP pads

/-- **Step 1.** On uniform matrices, the output is pseudorandom. -/
theorem on_uniform : 𝒟.Near ε ((unif _).bind (reduction (D := D) π μ P Y Ψ))
    (((π.dist.prod (unif (Fin K → Matrix R C F2))).prod (unif (Matrix R C F2))).map fun p => ((π.view p.1.1, p.1.2), p.2)) := by
  refine (Tests.Near.bind (unif ((Option (Fin K) → Matrix D C F2) × Matrix R D F2 × (ι → F2))) fun c _ =>
    Tests.Pseudorandom.replace pads fun p Z =>
      ((π.view p.1, fun k => Z (some k) + c.2.1 * c.1 (some k)), Z none + c.2.1 * c.1 none + codeword (P p.1) c.2.2)).congr ?_ ?_
  · rw [← law_of_onto (fun A : (Option (Fin K) → Matrix κ C F2) × (Option (Fin K) → Matrix D C F2) =>
      (fun k => (A.1 (some k)).fromRows (A.2 (some k)), (A.1 none).fromRows (A.2 none))) fun A =>
      ⟨(fun i => (i.elim A.2 A.1).submatrix .inl id, fun i => (i.elim A.2 A.1).submatrix .inr id),
        by simp [fromRows_submatrix_self]⟩]
    unfold reduction
    same_law
    simp only [fromCols_mul_fromRows, add_assoc]
  · refine Eq.trans (Law.bind_congr _ fun c => ?_) (Law.bind_const _ _)
    have onto (x) := law_of_onto (fun Z : Option (Fin K) → Matrix R C F2 =>
      (fun k => Z (some k) + c.2.1 * c.1 (some k), Z none + c.2.1 * c.1 none + codeword (P x) c.2.2)) fun Z =>
      ⟨fun i => i.elim (Z.2 + codeword (P x) c.2.2) Z.1 + c.2.1 * c.1 i, by simp [add_add_cancel_right]⟩
    refine Eq.trans (Law.bind_congr _ fun p => law_comp (onto p.1) fun Z => ((π.view p.1, Z.1), Z.2)) ?_
    same_law

/-- **Step 2.** On an instance whose left factor has independent columns in its last rows, the output is the taller instance. -/
theorem on_instance (mem : ∀ x ω i, Y x ω i ∈ code (P x)) (Q₁ : Matrix κ r F2) {Q₂ : Matrix D r F2}
    (full : Q₂.rank = Fintype.card r) (s : Fin K → F2) (X : Matrix r C F2) (E : Fin K → Matrix D C F2) :
    𝒟.Near ε ((unif (Fin K → Matrix κ C F2)).bind fun A => reduction π μ P Y Ψ
      (fun k => (A k).fromRows (E k), codeword (fun k => (A k).fromRows (E k)) s + Q₁.fromRows Q₂ * X)) (taller π P s X) := by
  classical
  obtain ⟨Q', inverse⟩ := rank_eq_card_width_iff_exists_left_inverse.1 full
  have drop (V : Type) [AddCommGroup V] [Finite V] := law_of_onto (fun (Z : Option (Fin K) → V) k => Z (some k))
    fun Z => ⟨fun i => i.elim 0 Z, rfl⟩
  refine (Tests.Near.bind (unif (Matrix R D F2 × (ι → F2))) fun c _ => Tests.Pseudorandom.replace pads fun p Z =>
    ((π.view p.1, fun k => Z (some k) + c.1 * E k),
      codeword (fun k => Z (some k) + c.1 * E k) s + codeword (P p.1) c.2 + c.1 * Q₂ * X)).congr (Eq.symm ?_) ?_
  · rw [← drop]
    unfold reduction
    to_expectations
    draw x from π.dist
    draw ω from μ
    obtain ⟨U₀, hU⟩ := add_mem (mem x ω none) (code_le (fun k => mem x ω (some k)) (codeword_mem _ s))
    draw A from (unif (Option (Fin K) → Matrix κ C F2)) adding fun i => Q₁ * Q' * i.elim 0 E
    draw B from (unif (Matrix R D F2)) adding Ψ x ω * (Q₁ * Q')
    draw U from (unif (ι → F2)) adding U₀
    have each (k) : (Ψ x ω).fromCols (B + Ψ x ω * (Q₁ * Q')) * (A (some k) + Q₁ * Q' * E k).fromRows (E k) =
        Ψ x ω * A (some k) + B * E k := by
      simp only [fromCols_mul_fromRows, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      cancel_pairs
    have noise : (Ψ x ω).fromCols (B + Ψ x ω * (Q₁ * Q')) * (Q₁.fromRows Q₂ * X) = B * Q₂ * X := by
      rw [← Matrix.mul_assoc _ _ X, fromCols_mul_fromRows, Matrix.add_mul B, Matrix.mul_assoc (Ψ x ω), Matrix.mul_assoc Q₁,
        inverse, Matrix.mul_one]
      exact congrArg (· * X) (by cancel_pairs)
    have sum (Z : Matrix R (κ ⊕ D) F2) (A : Fin K → Matrix (κ ⊕ D) C F2) : Z * codeword A s = codeword (fun k => Z * A k) s :=
      map_codeword (matrixProduct _ Z) A s
    simp only [Pi.add_apply, Option.elim, Matrix.mul_add _ (codeword _ _), sum, each, noise, codeword_add, hU, add_assoc]
    refine congrArg _ (congrArg _ ?_)
    simp only [codeword, smul_add, Finset.sum_add_distrib]
    cancel_pairs
  · unfold taller
    to_expectations
    simp only [← ex_unif_comp (drop (Matrix R C F2)), ← ex_unif_comp (law_of_onto (fun B : Matrix R D F2 => B * Q₂)
      fun Y => ⟨Y * Q', by simp [Matrix.mul_assoc, inverse]⟩)]
    match_sample B
    match_sample U
    match_sample x
    draw Z from (unif (Option (Fin K) → Matrix R C F2)) adding fun i => B * i.elim 0 E
    simp only [Pi.add_apply, Option.elim, add_add_cancel_right]

end Substitution

/-- A MinRank instance with `K` public matrices and noise of rank `r` looks uniform once an independent element of `𝒮` is
added. -/
def Tests.HardModulo (𝒟 : Tests) (ε : ℝ) (π : PublicPart) (𝒮 : π.Ω → Set (Matrix R C F2)) (K r : ℕ) : Prop :=
  ∃ (Ω : Type) (μ : Law Ω) (Y : π.Ω → Ω → Matrix R C F2), (∀ x ω, Y x ω ∈ 𝒮 x) ∧
    𝒟.Fools ε (π.withUniform (Fin K → Matrix R C F2)) (μ.prod (unif ((Fin K → F2) × Matrix R (Fin r) F2 × Matrix (Fin r) C F2)))
      fun (x, Γ) (ω, s, L, X) => codeword Γ s + Y x ω + L * X

namespace Tests
variable {P : π.Ω → ι → Matrix R C F2} {m b r w : ℕ}

/-- The two steps together: the taller instance is near the output of the reduction, which is pseudorandom. -/
theorem HidesCode.taller {μ : Law Ω} {Y : π.Ω → Ω → Option (Fin K) → Matrix R C F2} {Ψ : π.Ω → Ω → Matrix R κ F2}
    (hard : 𝒟.HidesCode ε K (uniformProduct (κ ⊕ Fin (r + u)) (Fin r) C)) (rare : 1 / 2 ^ u ≤ ε) (hP : AffineIn π.view P)
    (mem : ∀ x ω i, Y x ω i ∈ code (P x))
    (pads : 𝒟.Fools ε π (μ.prod (unif (Option (Fin K) → Matrix κ C F2))) fun x p i => Y x p.1 i + Ψ x p.1 * p.2 i) :
    𝒟.HardModulo (8 * ε) π (codes P) K r := by
  have real := Near.bind_mostly (unif (Mat (r + u) r)) (Near.nonneg hard) ((pr_dependent_columns (by simp)).trans rare)
    fun Q₂ full => Near.bind
      (unif (Matrix κ (Fin r) F2 × (Fin K → F2) × Matrix (Fin r) C F2 × (Fin K → Matrix (Fin (r + u)) C F2)))
      fun c _ => Substitution.on_instance hP pads mem c.1 full c.2.1 c.2.2.1 c.2.2.2
  have reduces : 𝒟.Near ε
      ((noisyCodeword (Fin K) (uniformProduct (κ ⊕ Fin (r + u)) (Fin r) C)).bind (Substitution.reduction π μ P Y Ψ))
      ((unif _).bind (Substitution.reduction (D := Fin (r + u)) π μ P Y Ψ)) := Near.process' hard _ _ (by dsimp only; affine)
  have ideal := Pseudorandom.of_uniform (𝒟 := 𝒟) (μ' := unif (Matrix R C F2)) (π.dist.prod (unif (Fin K → Matrix R C F2)))
    (fun y => (π.view y.1, y.2)) (Y := Prod.snd) fun _ _ => rfl
  refine ⟨_, unif (ι → F2), fun x => codeword (P x), fun x => codeword_mem (P x),
    (ideal.of_near (((real.symm.congr ?_ ?_).trans reduces).trans (Substitution.on_uniform hP pads))).mono (by linarith)⟩
  · unfold Substitution.taller
    same_law
  · rw [noisyCodeword, uniformProduct, law_prod, ← law_fromRows (R₁ := κ), ← law_fromRows_list (R₁ := κ)]
    same_law

/-- **Proposition 15.3,** from the conclusion of Lemma 15.5. The pad has `K + 1` blocks of columns, one for each matrix of the
instance. The instance needs about as many rows as the right factor of the pad's noise, and ends with as many as the pad. -/
theorem UniformRightPad.substitute {𝒮 : π.Ω → Set (Matrix R (Option (Fin K) × C) F2)} {ε' : ℝ}
    (pad : 𝒟.UniformRightPad ε' π 𝒮 w) (le : ε' ≤ ε) (hP : AffineIn π.view P)
    (sub : ∀ x, ∀ T ∈ 𝒮 x, ∀ i, T.submatrix id (i, ·) ∈ code (P x)) (hard : 𝒟.Near ε (minRank m b K r) (unif _))
    (rare : 1 / 2 ^ u ≤ ε) (rows : w + (r + u) ≤ m) (columns : Fintype.card C ≤ b) : 𝒟.HardModulo (8 * ε) π (codes P) K r := by
  obtain ⟨κ, _, Ω, μ, Y, Ψ, card, mem, fools⟩ := pad
  rw [← law_of_onto (fun Q : Option (Fin K) → Matrix κ C F2 => Matrix.of fun c (j : _ × C) => Q j.1 c j.2)
    fun Q => ⟨fun i => Q.submatrix id (i, ·), rfl⟩] at fools
  have pads := (fools.image (fun T i => T.submatrix id (i, ·)) fun T => ⟨.of fun c j => T j.1 c j.2, rfl⟩).mono le
  exact (hard.minRank_on (κ ⊕ Fin (r + u)) (Fin r) C (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) (by simp)
    columns).taller (μ := μ) (Ψ := Ψ) (Y := fun x ω i => (Y x ω).submatrix id (i, ·)) rare hP (fun x ω => sub x _ (mem x ω)) pads

end Tests
end PlainMinRank
