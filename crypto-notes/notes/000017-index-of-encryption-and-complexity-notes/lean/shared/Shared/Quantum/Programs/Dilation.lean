import Shared.Quantum.Programs.Reversible

/-! # A circuit as a projective measurement

Run the circuit, use its output, and run it backwards. On the input together with the ancillas, this is a projective
measurement. -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity
open scoped Kronecker
variable [Model] {α X K O J : Type} [Register α] [Register X] [Register K] [Register O] [Register J] {c : ℝ}

/-- A projective measurement of `K`, which reads `X`, and whose outcome can be computed, used and uncomputed at `c` gates each
way. -/
structure Measurement (c : ℝ) (X K O : Type) [Register X] [Register K] [Register O] : Type where
  part : Oracle → X → O → Op K
  isProjection : ∀ H x o, IsStarProjection (part H x o)
  orthogonal : ∀ H x o o', o ≠ o' → part H x o * part H x o' = 0
  total : ∀ H x, ∑ o, part H x o = 1
  use : ∀ {T T' : Type} [Register T] [Register T'] {c' : ℝ} {S : Oracle → X × O → Matrix T' T ℂ}, Reads c' S →
    Reads (2 * c + c') fun H x => ∑ o, part H x o ⊗ₖ S H (x, o)

/-- The measurement of the first register after a unitary. -/
def Measurement.after {W : Oracle → X → Matrix (O × J) K ℂ} (h : Reads c W) (onto : ∀ H x, W H x * (W H x)ᴴ = 1) :
    Measurement c X K O :=
  have mul (H x) (E F : O × J → Prop) : (W H x)ᴴ * proj E * W H x * ((W H x)ᴴ * proj F * W H x) =
      (W H x)ᴴ * proj (fun y => E y ∧ F y) * W H x := by
    simp only [← proj_mul_proj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W H x), onto, Matrix.one_mul]
  { part H x o := (W H x)ᴴ * proj (fun y : O × J => y.1 = o) * W H x
    isProjection H x o := .of_isHermitian (by simp [IsHermitian, Matrix.mul_assoc]) (by simp only [mul, and_self])
    orthogonal H x o o' hne := by
      have : proj (fun y : O × J => y.1 = o ∧ y.1 = o') = 0 :=
        (congrArg diagonal (funext fun _ => ite_eq_right fun h => hne (h.1.symm.trans h.2))).trans diagonal_zero
      rw [mul, this, Matrix.mul_zero, Matrix.zero_mul]
    total H x := by
      have : ∑ o, proj (fun y : O × J => y.1 = o) = 1 := by
        ext y y'
        rcases eq_or_ne y y' with rfl | e <;> simp [Matrix.sum_apply, proj, one_apply, *]
        refine (Fintype.sum_eq_single y.1 ?_).trans ?_
        exacts [fun _ h => ite_eq_right h.symm, ite_eq_left rfl]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, this, Matrix.mul_one, (h.isIsometry H x).conjTranspose_mul]
    use {T T' _ _ c' S} hS := by
      have middle := ((hS.fst (Y := J)).wire IsWiring.assoc.symm).uncurry
      refine ((((h.frame T).andThen middle).andThen ((h.inverse onto).frame T')).mono (by linarith)).congr fun H x => ?_
      have : (controlled fun y : O × J => S H ((Equiv.prodAssoc X O J).symm (x, y)).1) =
          ∑ o, proj (fun y : O × J => y.1 = o) ⊗ₖ S H (x, o) := by
        ext ⟨y, t'⟩ ⟨y', t⟩
        by_cases e : y = y' <;> simp [Matrix.sum_apply, controlled_apply, proj, e]
      simp only [this, Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc] }

/-- **Naimark's dilation,** with costs. -/
theorem Runs.measurement {V : Oracle → Matrix (O × J) (X × α) ℂ} (h : Runs c V) :
    ∃ (A : Type) (_ : Register A) (a₀ : A) (M : Measurement (c + 2 ^ 8 * len X) X (α × A) O), Creates 0 (ket a₀) ∧
      ∀ H x o ψ, normSq (M.part H x o *ᵥ tensor ψ (ket a₀)) = outcomeProb (V H *ᵥ tensor (ket x) ψ) (·.1 = o) := by
  obtain ⟨A, A', _, _, a₀, a₀', U, blank, -, hU, e⟩ := h
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  -- The unitary first loads the register that it reads into a blank one.
  let load (x : X) : α × (Shifted x₀ × A) ≃ (X × α) × A :=
    ⟨fun k => ((Equiv.swap x₀ x k.2.1.val, k.1), k.2.2), fun y => (y.1.2, ⟨Equiv.swap x₀ x y.1.1⟩, y.2),
      fun _ => by simp, fun _ => by simp⟩
  have loads : Reads (2 ^ 8 * len X) fun _ x => basisMap (load x) := by
    refine ((((((Shifted.runs x₀).reads.andThen (reads_swap (s := 0) (IsProj.hasCirc .id) x₀)).frame α).frame A).regroup .refl
      (IsWiring.assoc.symm.trans (IsWiring.comm.prod .refl))).mono
      (by push_cast; linarith [(len X).cast_nonneg (α := ℝ)])).congr fun _ x => ?_
    ext y k
    by_cases h₁ : y.2 = k.2.2 <;> by_cases h₂ : y.1.2 = k.1 <;>
      simp [basisMap_mul_basisMap, basisMap_apply, one_apply, load, Prod.ext_iff, h₁, h₂]
  have hW : Reads (c + 2 ^ 8 * len X) fun H x => (U H).submatrix (Equiv.prodAssoc O J A').symm (load x) :=
    (((loads.andThen hU.runs.reads).regroup IsWiring.assoc.symm .refl).mono (add_comm _ _).le).congr fun H x => by
      rw [mul_basisMap]; rfl
  refine ⟨Shifted x₀ × A, inferInstance, (⟨x₀⟩, a₀), .after hW fun H x => ?_, ((Shifted.blank x₀).pair blank).creates,
    fun H x o ψ => ?_⟩
  · have : U H * (U H)ᴴ = 1 := by simpa [IsIsometry] using hU.backward.isIsometry H
    rw [conjTranspose_submatrix, submatrix_mul_equiv, this, submatrix_one_equiv]
  · have back : IsIsometry ((U H).submatrix (Equiv.prodAssoc O J A').symm (load x))ᴴ := by
      rw [IsIsometry, conjTranspose_submatrix, conjTranspose_submatrix, submatrix_mul_equiv,
        (hU.backward.isIsometry H).conjTranspose_mul, submatrix_one_equiv]
    have result : (U H).submatrix (Equiv.prodAssoc O J A').symm (load x) *ᵥ tensor ψ (ket (⟨x₀⟩, a₀)) =
        tensor (V H *ᵥ tensor (ket x) ψ) (ket a₀') ∘ (Equiv.prodAssoc O J A').symm := by
      ext ⟨o, j, a'⟩
      simp only [Function.comp, tensor_apply, mulVec, dotProduct]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp [ket_apply, load, e]
    simp only [Measurement.after, ← mulVec_mulVec]
    rw [back.normSq_mulVec, ← outcomeProb_eq_normSq, result]
    refine (outcomeProb_comp_equiv _ (fun y : (O × J) × A' => y.1.1 = o) (Equiv.prodAssoc O J A').symm).trans ?_
    simpa using outcomeProb_tensor (V H *ᵥ tensor (ket x) ψ) (ket a₀') (·.1 = o) fun _ => True

end Shared.Quantum
