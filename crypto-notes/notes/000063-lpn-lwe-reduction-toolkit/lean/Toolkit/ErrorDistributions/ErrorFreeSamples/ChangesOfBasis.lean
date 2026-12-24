import Toolkit.ErrorDistributions.ErrorFreeSamples.InventedUnknowns
import Toolkit.ErrorDistributions.ErrorFreeSamples.RightInverse
/-!
# Two random changes of basis

Over a local ring, `M` is a uniform invertible matrix. Over any ring, `M` is a product of two random shears, which is also
much cheaper to apply. In both cases the first `J` rows of `M` are nearly uniform.
-/
namespace Toolkit.ErrorFreeSamples
noncomputable section
open Classical Law Matrix
open Completion (top bot)
open Fintype (card)
variable {B : Operations} {R : Type} {n m J : ℕ}

theorem fromCols_steps :
    Computes B (fun p : Matrix (Fin m) (Fin J) R × Matrix (Fin m) (Fin n) R => fromCols p.1 p.2) (m * (J + n + 1)) := by
  unfold fromCols; wire; cost

theorem above_steps {N : Type} [Finite N] :
    Computes B (fun p : Matrix (Fin m) N R × Matrix (Fin J) N R => above p.1 p.2) (m + J) := append_steps (Y := N → R)

variable [CommRing R]

/-! ## A uniform invertible matrix -/

section
variable [Finite R] (ι : Fin J ⊕ Fin n ≃ Fin (n + J))

/-- Its first `J` rows are uniform, conditioned on having rank `J` over the residue field. -/
theorem uniformGL_nearlyUniform {ρ : ℕ} (res : LocalWithResidue R ρ) :
    NearlyUniform (uniformGL R (Fin (n + J))) (top ι) ((ρ : ℝ)⁻¹ ^ n / (ρ - 1)) := fun F bounded => by
  refine (Completion.abs_ex_le_top ι F bounded).trans (add_le_add le_rfl ?_)
  simpa only [Fintype.card_fin] using
    Completion.miss_le (a := Fin J) (b := Fin n) (m := Fin (n + J)) res (by simp [add_comm])

variable [Arith B R]

theorem invent_steps :
    Program B (fun p : Samples R (Fin m) (Fin n) × Matrix (Fin (n + J)) (Fin (n + J)) R => invent ι p.2 p.1)
      (2 * m * (n + J + 2) ^ 2 + n + 7 * J) := by
  have rows {k : Type} [Fintype k] (f : k → Fin (n + J)) :
      Computes B (fun M : Matrix (Fin (n + J)) (Fin (n + J)) R => M.submatrix f id) (0 + card k) :=
    Computes.reindex (Y := Fin (n + J) → R) (r := f) Computes.id
  have program : Program B (fun p : Samples R (Fin m) (Fin n) × Matrix (Fin (n + J)) (Fin (n + J)) R => do
      let P ← unif (Matrix (Fin m) (Fin J) R)
      let t ← unif (Fin J → R)
      pure (above (fromCols P p.1.1 * p.2.submatrix ι id) (p.2.submatrix (ι ∘ .inl) id),
        Fin.append (fun i => P i ⬝ᵥ t + p.1.2 i) t)) (2 * m * (n + J + 2) ^ 2 + n + 7 * J) := by
    wire [rows ι, rows (ι ∘ .inl), above_steps (B := B) (R := R) (m := m) (J := J) (N := Fin (n + J)),
      fromCols_steps (B := B) (R := R) (m := m) (J := J) (n := n), append_steps (B := B) (Y := R) (m := m) (J := J)]
    cost
  refine program.congr fun ⟨⟨A, b⟩, M⟩ => ?_
  have product (P : Matrix (Fin m) (Fin J) R) : fromCols P A * M.submatrix ι id = P * top ι M + A * bot ι M := by
    ext i j; simp [Matrix.mul_apply, fromCols, top, bot]
  simp only [product]; rfl

theorem bot_mulVec_steps :
    Computes B (fun p : Matrix (Fin (n + J)) (Fin (n + J)) R × (Fin (n + J) → R) => bot ι p.1 *ᵥ p.2)
      (2 * n * (n + J + 1)) :=
  (Computes.array fun i => (Computes.id.fst.row (i := ι (.inr i))).dot Computes.id.snd).le (by cost)

end

/-! ## A product of two shears -/

variable (X : Matrix (Fin J) (Fin n) R) (Y : Matrix (Fin n) (Fin J) R)

/-- The matrix `(I X; 0 I) (I 0; Y I)`. -/
def shears : Matrix (Fin J ⊕ Fin n) (Fin J ⊕ Fin n) R := fromBlocks (1 + X * Y) X Y 1

theorem bot_shears_mulVec (x : Fin J ⊕ Fin n → R) : bot (.refl _) (shears X Y) *ᵥ x = Y *ᵥ (x ∘ .inl) + x ∘ .inr :=
  (fromCols_mulVec Y 1 x).trans (by rw [one_mulVec])

theorem shears_unit : IsUnit (shears X Y).det := by simp [shears]

variable [Finite R]

/-- Its first `J` rows are `(I + X Y, X)`, and `X Y` is uniform whenever `X` has a right inverse. -/
theorem shears_nearlyUniform (few : J ≤ n) :
    NearlyUniform (unif (Matrix (Fin J) (Fin n) R × Matrix (Fin n) (Fin J) R)) (fun c => top (.refl _) (shears c.1 c.2))
      (2 * J * nonUnits R ^ (n - J + 1)) := fun F bounded => by
  have ideal : (unif _).ex F = (unif _).ex fun X => (unif _).ex fun U => F (fromCols U X) := by
    rw [← ex_unif_pair fun p : _ × _ => F (fromCols p.2 p.1)]
    refine (ex_unif_onto (fun p : _ × _ => fromCols p.2 p.1) (fun _ _ => ?_)
      (fun Z => ⟨(Z.submatrix id .inr, Z.submatrix id .inl), ?_⟩) F).symm <;> ext i (j | j) <;> rfl
  have rare := pr_not_onto (R := R) (k := Fin J) (n := Fin n) (d := n - J) (by simp; omega)
  rw [Fintype.card_fin] at rare
  rw [← sub_le_iff_le_add', ideal, ex_unif_pair, mul_assoc]
  refine (abs_sub_abs_le_abs_sub _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left rare zero_le_two))
  rw [← ex_sub, pr, ← ex_const_mul]
  refine (abs_ex_le _ _).trans (ex_mono _ fun X => ?_)
  split
  · rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add ((abs_ex_le _ _).trans (ex_le_const _ fun _ => bounded _))
      ((abs_ex_le _ _).trans (ex_le_const _ fun _ => bounded _)))
  · next onto =>
    obtain ⟨X', inverse⟩ := not_not.1 onto
    have same : ((unif _).ex fun Y => F (top (.refl _) (shears X Y))) = (unif _).ex fun U => F (fromCols U X) :=
      (ex_unif_onto (fun Y : Matrix (Fin n) (Fin J) R => X * Y) (Matrix.mul_add X)
        (fun U => ⟨X' * U, by simp only [← Matrix.mul_assoc, inverse, Matrix.one_mul]⟩)
        fun U => F (fromCols (1 + U) X)).trans (ex_unif_add_left 1 fun U => F (fromCols U X))
    rw [same, sub_self, abs_zero, mul_zero]

variable [Arith B R]

/-- The program applies the two shears one after the other, and never forms their product. -/
theorem invent_shears_steps :
    Program B (fun p : Samples R (Fin m) (Fin n) × Matrix (Fin J) (Fin n) R × Matrix (Fin n) (Fin J) R =>
      invent (.refl _) (shears p.2.1 p.2.2) p.1) ((m + J + 1) * (4 * J + 6) * (n + 4)) := by
  have program : Program B (fun p : Samples R (Fin m) (Fin n) × Matrix (Fin J) (Fin n) R × Matrix (Fin n) (Fin J) R => do
      let P ← unif (Matrix (Fin m) (Fin J) R)
      let t ← unif (Fin J → R)
      let A' ← pure (P * p.2.1 + p.1.1)
      pure (above (fromCols (P + A' * p.2.2) A') (fromCols (1 + p.2.1 * p.2.2) p.2.1), Fin.append (P *ᵥ t + p.1.2) t))
      ((m + J + 1) * (4 * J + 6) * (n + 4)) := by
    wire [above_steps (B := B) (R := R) (m := m) (J := J) (N := Fin J ⊕ Fin n),
      fromCols_steps (B := B) (R := R) (m := m) (J := J) (n := n),
      fromCols_steps (B := B) (R := R) (m := J) (J := J) (n := n), append_steps (B := B) (Y := R) (m := m) (J := J)]
    cost
  refine program.congr fun ⟨⟨A, b⟩, X, Y⟩ => ?_
  have product (P : Matrix (Fin m) (Fin J) R) : P * top (.refl _) (shears X Y) + A * bot (.refl _) (shears X Y)
      = fromCols (P * (1 + X * Y) + A * Y) (P * X + A * (1 : Matrix (Fin n) (Fin n) R)) := by ext i (j | j) <;> rfl
  simp only [invent, pure_bind, product, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
  rfl

theorem bot_shears_steps :
    Computes B (fun p : (Matrix (Fin J) (Fin n) R × Matrix (Fin n) (Fin J) R) × (Fin J ⊕ Fin n → R) =>
      bot (.refl _) (shears p.1.1 p.1.2) *ᵥ p.2) (n * (2 * J + 5) + J) := by
  simp only [bot_shears_mulVec]; wire; cost

theorem shears_draw_steps :
    Draws B (unif (Matrix (Fin J) (Fin n) R × Matrix (Fin n) (Fin J) R)) (6 * J * n + J + n) :=
  ((Program.pair Program.uniformMat Program.uniformMat).le (by cost)).congr fun _ => joint_uniform.symm

end
end Toolkit.ErrorFreeSamples
