import Forrelation.Background.Multiplication
import Forrelation.Pairs.Minors
import Shared.LinearAlgebra.RankBlocks
import Shared.Probability.Fourier.Degree

/-!
# Multiplication by a matrix of polynomials (Definition 9.4 and Lemma 9.5)

Each base point `b` gives a basis of monomials in the variables `xᵢ ⊕ bᵢ`, and so a matrix for multiplication by `P`.
Flipping a bit of the base point conjugates that matrix by a change of basis, which only ever drops that one variable from a
monomial.
-/

noncomputable section
namespace Forrelation.Projections
open Finset Function Matrix
open Cube (flipAt)
open scoped Kronecker

variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] {A B : MonomialMatrix ι κ K}
  {S : Set (ι → Bool)} {t' t : Monomial ι κ}

/-! ## Products of triangular matrices -/

theorem exists_link (ne : (A * B) t' t ≠ 0) : ∃ x, A t' x ≠ 0 ∧ B x t ≠ 0 :=
  (exists_ne_zero_of_sum_ne_zero ne).imp fun _ h => mul_ne_zero_iff.1 h.2

theorem triangular_mul (hA : Triangular A) (hB : Triangular B) : Triangular (A * B) := fun _ _ ne =>
  (exists_link ne).elim fun _ h => (hB _ _ h.2).trans (hA _ _ h.1)

theorem minor_mul (hS : S.OrdConnected) (hA : Triangular A) (hB : Triangular B) : minor S (A * B) = minor S A * minor S B :=
  block_mul _ fun _ _ _ row column ne ne' => hS.out column row ⟨hB _ _ ne', hA _ _ ne⟩

theorem degree_lt {g : ι → ℕ} {T T' : ι → Bool} {i : ι} (le : T ≤ T') (differ : T i ≠ T' i) (pos : 0 < g i) :
    degree g T < degree g T' :=
  have keeps : T i = true → T' i = true := le i
  sum_lt_sum_of_subset (i := i) (monotone_filter_right _ fun l _ => le l) (by grind) (by grind) pos
    fun _ _ _ => Nat.zero_le _

variable [DecidableEq κ]

/-! ## From values to coefficients -/

/-- A map that is given on the values of functions, written in the basis of monomials. -/
def inBasis (A : MonomialMatrix ι κ K) : MonomialMatrix ι κ K :=
  moebius K ι ⊗ₖ (1 : Matrix κ κ K) * A * zeta K ι ⊗ₖ (1 : Matrix κ κ K)

private theorem inverse : zeta K ι ⊗ₖ (1 : Matrix κ κ K) * moebius K ι ⊗ₖ (1 : Matrix κ κ K) = 1 := by
  rw [← mul_kronecker_mul, zeta_mul_moebius, Matrix.one_mul, one_kronecker_one]

theorem inBasis_one : inBasis (1 : MonomialMatrix ι κ K) = 1 := by
  rw [inBasis, Matrix.mul_one, mul_eq_one_comm, inverse]

theorem inBasis_mul (A B : MonomialMatrix ι κ K) : inBasis A * inBasis B = inBasis (A * B) := by
  simp only [inBasis, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (zeta K ι ⊗ₖ _), inverse, Matrix.one_mul]

theorem inBasis_apply (A : MonomialMatrix ι κ K) (t' t : Monomial ι κ) :
    inBasis A t' t = ∑ x', moebius K ι t'.1 x' * ∑ x, A (x', t'.2) (x, t.2) * zeta K ι x t.1 := by
  rw [inBasis, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The change of basis is triangular, so it can be made inside an interval. -/
theorem rankOn_inBasis (hS : S.OrdConnected) (hA : Triangular A) : rankOn (inBasis A) S = rankOn A S := by
  have toCoefficients : Triangular (moebius K ι ⊗ₖ (1 : Matrix κ κ K)) := fun _ _ ne =>
    le_of_moebius_ne_zero (left_ne_zero_of_mul ne)
  have toValues : Triangular (zeta K ι ⊗ₖ (1 : Matrix κ κ K)) := fun _ _ ne => le_of_zeta_ne_zero (left_ne_zero_of_mul ne)
  have le {X A Y : MonomialMatrix ι κ K} (hX : Triangular X) (hA : Triangular A) (hY : Triangular Y) :
      rankOn (X * A * Y) S ≤ rankOn A S := by
    rw [rankOn, minor_mul hS (triangular_mul hX hA) hY, minor_mul hS hX hA]
    exact Nat.cast_le.2 (rank_mul_mul_le _ _ _)
  refine (le toCoefficients hA toValues).antisymm (le_trans (le_of_eq ?_)
    (le toValues (triangular_mul (triangular_mul toCoefficients hA) toValues) toCoefficients))
  simp only [← Matrix.mul_assoc, inverse, Matrix.one_mul]
  rw [Matrix.mul_assoc, inverse, Matrix.mul_one]

/-! ## Multiplication -/

variable {P : (ι → Bool) → Matrix κ κ K} {d : ℕ} {b : ι → Bool}

/-- Multiplication by `P`, on the values of functions. -/
def pointwise (P : (ι → Bool) → Matrix κ κ K) : MonomialMatrix ι κ K :=
  (blockDiagonal P).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem pointwise_apply : pointwise P t' t = if t'.1 = t.1 then P t'.1 t'.2 t.2 else 0 := blockDiagonal_apply ..

/-- Multiplication by `P`, in the basis of monomials that belongs to the base point `b`. -/
def multiplier (P : (ι → Bool) → Matrix κ κ K) (b : ι → Bool) : MonomialMatrix ι κ K := inBasis (pointwise (translate b P))

theorem multiplier_idempotent (idempotent : ∀ x, P x * P x = P x) (b : ι → Bool) :
    multiplier P b * multiplier P b = multiplier P b := by
  rw [multiplier, inBasis_mul, pointwise, submatrix_mul_equiv, ← blockDiagonal_mul]
  simp only [translate_apply, idempotent]
  rfl

/-- On a subcube, the rank of multiplication is the sum of the ranks at the points. -/
theorem rankOn_multiplier (hS : S.OrdConnected) :
    rankOn (multiplier P b) S = ∑ x, countOne x S * (P (x - b)).rank := by
  have diagonal : Triangular (pointwise (translate b P)) := fun t' t ne => by
    rw [pointwise_apply] at ne
    exact (ite_ne_right_iff.1 ne).1.ge
  have restricted : minor S (pointwise (translate b P)) = pointwise (S.indicator (translate b P)) := by
    ext t' t
    by_cases mem : t.1 ∈ S <;> by_cases e : t'.1 = t.1 <;> simp [minor, block, pointwise_apply, mem, e]
  rw [multiplier, rankOn_inBasis hS diagonal, rankOn, restricted, pointwise, rank_submatrix, rank_blockDiagonal,
    Nat.cast_sum]
  exact sum_congr rfl fun x _ => by by_cases mem : x ∈ S <;> simp [countOne, mem]

/-- **Lemma 9.5.** If no weight exceeds `c`, then multiplication raises degrees by at most `c d`. -/
theorem multiplier_band (hP : ∀ e' e, HasCubeDegreeLE (fun x => P x e' e) d) (ne : multiplier P b t' t ≠ 0) :
    t.1 ≤ t'.1 ∧ ∀ (g : ι → ℕ) (c : ℕ), (∀ i, g i ≤ c) → degree g t'.1 ≤ degree g t.1 + c * d := by
  obtain ⟨le, near⟩ := multiplication_band (degree_translate (hP t'.2 t.2) b) (T' := t'.1) (T := t.1)
    (by simpa [multiplier, inBasis_apply, pointwise_apply, multiplication_apply] using ne)
  refine ⟨le, fun g c bounded => ?_⟩
  have complement (T : ι → Bool) : degree g T + degree (c - g ·) T = c * size T := by
    simp only [degree, ← sum_add_distrib, Nat.add_sub_cancel' (bounded _), sum_const, smul_eq_mul, size, mul_comm]
  linarith [complement t.1, complement t'.1, degree_mono (c - g ·) le, Nat.mul_le_mul_left c near]

/-! ## Changing the base point -/

/-- Flipping the bit `i` of a point. -/
def flipPoint (i : ι) : Equiv.Perm (Monomial ι κ) :=
  ⟨fun t => (flipAt i t.1, t.2), fun t => (flipAt i t.1, t.2), fun _ => by simp, fun _ => by simp⟩

/-- The change of basis that replaces the variable `xᵢ` by `1 - xᵢ`. -/
def baseChange (i : ι) : MonomialMatrix ι κ K := inBasis (submatrix 1 (flipPoint i) (Equiv.refl _))

theorem baseChange_mul_self (i : ι) : (baseChange i * baseChange i : MonomialMatrix ι κ K) = 1 := by
  rw [baseChange, inBasis_mul, one_submatrix_mul]
  exact (congrArg _ (Matrix.ext fun t' t => congrArg ((1 : MonomialMatrix ι κ K) · t)
    ((flipPoint i).left_inv t'))).trans inBasis_one

theorem multiplier_flipAt (i : ι) : multiplier P (flipAt i b) = baseChange i * multiplier P b * baseChange i := by
  have commute (x : ι → Bool) : x - flipAt i b = flipAt i x - b := funext fun l => by
    have negation (a : Bool) : BitType.not a = !a := rfl
    by_cases e : l = i <;> simp [Bool.sub_eq_xor, e, Cube.flipAt_of_ne, negation]
  rw [multiplier, multiplier, baseChange, inBasis_mul, inBasis_mul, one_submatrix_mul, mul_submatrix_one]
  refine congrArg _ (Matrix.ext fun t' t => ?_)
  simp [pointwise_apply, flipPoint, commute, (Involutive.injective (Cube.flipAt_flipAt (B := Bool) i)).eq_iff]

/-- The change of basis can only drop the variable `i` from a monomial. -/
theorem baseChange_ne_zero {i : ι} (ne : (baseChange i : MonomialMatrix ι κ K) t' t ≠ 0) :
    t'.1 ≤ t.1 ∧ ∀ l ≠ i, t'.1 l = t.1 l := by
  have without {T : ι → Bool} (absent : T i = false) (x : ι → Bool) : zeta K ι (flipAt i x) T = zeta K ι x T :=
    prod_congr rfl fun l _ => by by_cases e : l = i <;> simp [e, absent, cubePoint, Cube.flipAt_of_ne]
  obtain ⟨a, a', expand⟩ : ∃ a a' : K, ∀ x,
      zeta K ι (flipAt i x) t.1 = zeta K ι x t.1 * a + zeta K ι x (update t.1 i false) * a' := by
    cases state : t.1 i
    · exact ⟨1, 0, by simp [without state]⟩
    · have split (x : ι → Bool) := zeta_update (K := K) x (update t.1 i false) i
      rw [update_idem, ← state, update_eq_self] at split
      refine ⟨-1, 1, fun x => ?_⟩
      have flipped : flipAt i x i = !x i := Cube.flipAt_self i x
      rw [split, split, without (update_self ..)]
      cases e : x i <;> simp only [cubePoint, flipped, e] <;> simp
  have entry : (moebius K ι * zeta K ι) t'.1 t.1 * a + (moebius K ι * zeta K ι) t'.1 (update t.1 i false) * a' ≠ 0 := by
    simp only [Matrix.mul_apply, sum_mul, ← sum_add_distrib, mul_assoc, ← mul_add, ← expand]
    by_cases e : t'.2 = t.2 <;> simp [baseChange, inBasis_apply, flipPoint, Matrix.one_apply, e] at ne
    exact ne
  obtain e | e : t'.1 = t.1 ∨ t'.1 = update t.1 i false := by
    by_contra! neither
    simp [moebius_mul_zeta, neither.1, neither.2] at entry
  · simp [e]
  · exact e ▸ ⟨fun l => by by_cases e : l = i <;> simp [e], fun l ne => update_of_ne ne ..⟩

/-! ## Admissible families -/

/-- **Definition 9.4.** A matrix for each base point. Each is triangular and raises degrees by at most `D`, and the linear
map that they represent does not depend on the bits of the base point in `F`. -/
structure Admissible (g : ι → ℕ) (D : ℕ) (F : Finset ι) (A : (ι → Bool) → MonomialMatrix ι κ K) : Prop where
  triangular : ∀ b, Triangular (A b)
  band : ∀ b t' t, A b t' t ≠ 0 → degree g t'.1 ≤ degree g t.1 + D
  invariant : ∀ b, ∀ i ∈ F, A (flipAt i b) = baseChange i * A b * baseChange i

variable {g : ι → ℕ} {D D' : ℕ} {F : Finset ι} {A A' : (ι → Bool) → MonomialMatrix ι κ K}

theorem Admissible.mono (h : Admissible g D F A) (le : D ≤ D') : Admissible g D' F A :=
  ⟨h.triangular, fun b t' t ne => (h.band b t' t ne).trans (Nat.add_le_add_left le _), h.invariant⟩

theorem Admissible.mul (h : Admissible g D F A) (h' : Admissible g D' F A') :
    Admissible g (D + D') F fun b => A b * A' b where
  triangular b := triangular_mul (h.triangular b) (h'.triangular b)
  band b t' t ne := (exists_link ne).elim fun x link => by linarith [h.band b t' x link.1, h'.band b x t link.2]
  invariant b i mem := by
    simp only [h.invariant b i mem, h'.invariant b i mem, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (baseChange i) (baseChange i), baseChange_mul_self, Matrix.one_mul]

end Forrelation.Projections
