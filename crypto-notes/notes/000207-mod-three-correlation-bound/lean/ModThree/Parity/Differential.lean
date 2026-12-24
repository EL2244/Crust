import ModThree.Background.Cube
import ModThree.Rank.Multiplication
import ModThree.Rank.Pairs
import Shared.Algebra.Hamming

/-!
# A change of basis turns the product into a sum (Steps 2 to 4 of Theorem 6.1)

We write `δ` for the paper's `∂`, and outputs as signs, so that parity is `χ = ±1`. We first list what `δ` has to
satisfy and show why that forces mistakes (Step 3). Then we put blocks together (Steps 2 and 4).
-/

noncomputable section

namespace ModThree

open Matrix Module Algebra Kronecker

variable {ι I J K : Type} [Fintype ι] [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {d D k : ℕ}

/-- `A` raises degrees by at most `d`, and the commutator `[δ, A]` raises them by at most `d - D`. -/
def Tame (deg : I → ℤ) (δ : Matrix I I K) (D : ℕ) (A : Matrix I I K) (d : ℤ) : Prop :=
  Raises deg A d ∧ Raises deg (δ * A - A * δ) (d - D)

variable (K ι I) in
/-- What Step 1 builds on one block, and Step 2 on all blocks: a basis with degrees, and a map `δ` of degree `D` that
squares to zero, anticommutes with parity, and nearly commutes with the variables. -/
structure Differential (D : ℕ) where
  basis : Basis I K ((ι → Bool) → K)
  deg : I → ℤ
  δ : Matrix I I K
  χ : Matrix I I K
  parity_eq : leftMulMatrix basis (fun x => sign (parity x)) = χ
  keeps_degrees : leadingPart deg χ 0 = χ
  raises : Raises deg δ D
  square : δ * δ = 0
  anticommutes : δ * χ = -(χ * δ)
  tame : ∀ i, Tame deg δ D (leftMulMatrix basis fun x => sign (x i)) 1

namespace Differential

variable (F : Differential ι I K D)

/-- The leading part of `δ`. -/
def N : Matrix I I K := leadingPart F.deg F.δ D

theorem χ_raises : Raises F.deg F.χ 0 := F.keeps_degrees ▸ raises_leadingPart

theorem χ_square : F.χ * F.χ = 1 := by
  rw [← F.parity_eq, ← map_mul, ← map_one (leftMulMatrix F.basis)]
  exact congrArg _ (funext fun _ => sign_mul_self _)

theorem leadingPart_χ_mul : leadingPart F.deg (F.χ * F.δ) D = F.χ * F.N := by
  simpa [F.keeps_degrees, N] using F.χ_raises.leadingPart_mul F.raises

theorem N_square : F.N * F.N = 0 := by
  rw [N, ← F.raises.leadingPart_mul F.raises, F.square, (Raises.zero (D := -1)).leadingPart_eq_zero (by omega)]

theorem N_anticommutes : F.N * F.χ = -(F.χ * F.N) := by
  have := F.raises.leadingPart_mul F.χ_raises
  rwa [F.anticommutes, ← neg_one_smul K, add_zero, leadingPart_smul, leadingPart_χ_mul, F.keeps_degrees,
    neg_one_smul, eq_comm] at this

/-- A polynomial in the variables `yᵢ` is tame, by the product rule for commutators. -/
theorem tame_polynomial {Q : (ι → Bool) → K} (hQ : HasDegreeLEIn (fun x i => sign (x i)) Q d) :
    Tame F.deg F.δ D (leftMulMatrix F.basis Q) d := by
  induction hQ using HasDegreeLEIn.induction with
  | const a d =>
    rw [show (fun _ : ι → Bool => a) = a • 1 by ext; simp, map_smul, map_one]
    exact ⟨(Raises.one.smul a).mono (by omega), by simpa using Raises.zero⟩
  | add f g d _ _ hf hg =>
    rw [show (fun x => f x + g x) = f + g from rfl, map_add, Tame, mul_add, add_mul, add_sub_add_comm]
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | mul_coord f d i _ hf =>
    have rule (A B : Matrix I I K) : F.δ * (A * B) - A * B * F.δ = (F.δ * A - A * F.δ) * B + A * (F.δ * B - B * F.δ) := by
      simp [mul_sub, sub_mul, mul_assoc]
    rw [show (fun x => f x * sign (x i)) = f * fun x => sign (x i) from rfl, map_mul, Tame, rule]
    exact ⟨hf.1.mul (F.tame i).1, ((hf.2.mul (F.tame i).1).mono (by omega)).add ((hf.1.mul (F.tame i).2).mono (by omega))⟩

/-- **Step 3: the change of basis.** After conjugation by `1 + δ`, the leading part of `χ - Q` is `-2χN`. So the rank of
`N` bounds the number of mistakes of `Q` from below. -/
theorem rank_le_mistakes [DecidableEq ι] [DecidableEq K] (two : (2 : K) ≠ 0) {Q : (ι → Bool) → K} (hQ : HasCubeDegreeLE Q d)
    (less : d < D) : F.N.rank ≤ hammingDist Q fun x => sign (parity x) := by
  obtain ⟨low, commutator⟩ := F.tame_polynomial (Q := Q) (d := d) <| hQ.comp_affine (g := id) fun i =>
    (((HasDegreeLEIn.const 1).sub (.coord i)).const_mul 2⁻¹).congr fun x => by simp [sign_eq, two]; rfl
  have mistakes : (F.χ - leftMulMatrix F.basis Q).rank = hammingDist Q fun x => sign (parity x) := by
    rw [← F.parity_eq, ← map_sub, rank_leftMulMatrix, hammingDist_comm, hammingDist_eq_hammingNorm_sub]
  generalize leftMulMatrix F.basis Q = A at *
  have conjugate : (1 + F.δ) * (F.χ - A) * (1 - F.δ) =
      (-2 : K) • (F.χ * F.δ) + (F.χ - A - (F.δ * A - A * F.δ) - F.δ * (F.δ * A - A * F.δ)) := by
    simp only [mul_sub, sub_mul, add_mul, one_mul, mul_one, ← mul_assoc, F.anticommutes, neg_mul, mul_assoc F.χ F.δ F.δ,
      F.square, mul_zero, zero_mul, neg_smul, two_smul]
    abel
  have top : Raises F.deg ((-2 : K) • (F.χ * F.δ)) D := ((F.χ_raises.mul F.raises).mono (by omega)).smul _
  have rest : Raises F.deg (F.χ - A - (F.δ * A - A * F.δ) - F.δ * (F.δ * A - A * F.δ)) d :=
    (((F.χ_raises.mono (by omega)).sub low).sub (commutator.mono (by omega))).sub ((F.raises.mul commutator).mono (by omega))
  have leading := top.rank_leadingPart_le_add rest (by omega)
  rw [← conjugate, leadingPart_smul, Matrix.rank_smul (neg_ne_zero.2 two), leadingPart_χ_mul] at leading
  calc F.N.rank ≤ (F.χ * F.N).rank := by simpa [← mul_assoc, χ_square] using rank_mul_le_right F.χ (F.χ * F.N)
    _ ≤ _ := leading.trans ((rank_mul_mul_le _ _ _).trans mistakes.le)

/-! ## Steps 2 and 4: all blocks -/

/-- On no bits, `δ = 0` will do. -/
def empty [IsEmpty ι] (b : Basis I K ((ι → Bool) → K)) : Differential ι I K D where
  basis := b
  deg := 0
  δ := 0
  χ := 1
  parity_eq := (congrArg _ (funext fun x => by simp [sign_parity, weight_eq_sum])).trans (map_one _)
  keeps_degrees := leadingPart_one
  raises := .zero
  square := by simp
  anticommutes := by simp
  tame := isEmptyElim

variable {β : Fin (k + 1) → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (F : Differential (β 0) I K D)
  (F' : Differential (Σ i : Fin k, β i.succ) J K D)

/-- A block is put in front of the others. The new map is `δ + χδ'`. -/
def cons : Differential (Σ i, β i) (I × J) K D where
  basis := productBasis (splitFirst β) F.basis F'.basis
  deg := sumDeg F.deg F'.deg
  δ := F.δ ⊗ₖ 1 + F.χ ⊗ₖ F'.δ
  χ := F.χ ⊗ₖ F'.χ
  parity_eq := by
    rw [← F.parity_eq, ← F'.parity_eq]
    refine leftMulMatrix_productBasis _ _ _ _ _ fun x => ?_
    simp only [sign_parity, weight_eq_sum_blocks, Fin.sum_univ_succ, pow_add]
    rfl
  keeps_degrees := by rw [F.χ_raises.leadingPart_kronecker F'.χ_raises (add_zero 0), F.keeps_degrees, F'.keeps_degrees]
  raises := (F.raises.kronecker .one).add (F.χ_raises.kronecker F'.raises)
  square := by
    simp only [mul_add, add_mul, ← mul_kronecker_mul, F.square, F'.square, F.anticommutes, one_mul, mul_one]
    ext
    simp
  anticommutes := by
    simp only [mul_add, add_mul, ← mul_kronecker_mul, F.anticommutes, F'.anticommutes, one_mul, mul_one]
    ext
    simp [add_comm]
  tame := fun ⟨i, j⟩ => by
    cases i using Fin.cases with
    | zero =>
      have commutes :
          F.χ * leftMulMatrix F.basis (fun x => sign (x j)) = leftMulMatrix F.basis (fun x => sign (x j)) * F.χ := by
        rw [← F.parity_eq, ← map_mul, mul_comm, map_mul]
      erw [leftMulMatrix_fst (splitFirst β) F.basis F'.basis fun x => sign (x j)]
      refine ⟨(F.tame j).1.kronecker .one, ((F.tame j).2.kronecker .one).congr ?_⟩
      simp only [mul_add, add_mul, ← mul_kronecker_mul, commutes, one_mul, mul_one]
      ext
      simp [sub_mul]
    | succ i =>
      erw [leftMulMatrix_snd (splitFirst β) F.basis F'.basis fun x => sign (x ⟨i, j⟩)]
      refine ⟨Raises.one.kronecker (F'.tame ⟨i, j⟩).1, (F.χ_raises.kronecker (F'.tame ⟨i, j⟩).2).congr ?_⟩
      simp only [mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one]
      ext
      simp [mul_sub]

/-- **Step 4: the rank of `N`.** To remain unpaired, a vector has to be unpaired in every block. -/
theorem unpaired_cons : unpaired (F.cons F').N ≤ unpaired F.N * unpaired F'.N := by
  have : (F.cons F').N = F.N ⊗ₖ 1 + F.χ ⊗ₖ F'.N := by
    simp only [N, cons, leadingPart_add, F.raises.leadingPart_kronecker .one (add_zero _),
      F.χ_raises.leadingPart_kronecker F'.raises (zero_add _), leadingPart_one, F.keeps_degrees]
  exact this ▸ unpaired_signedSum F.N_square F'.N_square F.χ_square F.N_anticommutes

end Differential

end ModThree
