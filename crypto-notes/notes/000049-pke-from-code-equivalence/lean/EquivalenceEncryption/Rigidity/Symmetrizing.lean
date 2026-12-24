import EquivalenceEncryption.Background.Codes
import EquivalenceEncryption.Rigidity.SmallMatrices.OneClass

/-! # Making the matrix symmetric

If `X` preserves a self-dual code, then so do `Xᵀ`, `X + Xᵀ` and `X - Xᵀ`. So it is enough to rule out symmetric and skew-symmetric
matrices, with entries twice as large. -/

noncomputable section
namespace EquivalenceEncryption.Rigidity
open Matrix Finset
open scoped Classical
variable {p : OddPrime} {n B : ℕ} {C : Code p n} {N : Table p n} {ε : 𝔽 p}

/-- The residues of the integers in `[-2 B, 2 B]`. -/
def smallResidues (p : OddPrime) (B : ℕ) : Finset (𝔽 p) := (Icc (-(2 * B : ℤ)) (2 * B)).image Int.cast

theorem card_smallResidues_le (p : OddPrime) (B : ℕ) : #(smallResidues p B) ≤ 4 * B + 1 :=
  card_image_le.trans (by rw [Int.card_Icc]; omega)

/-- A matrix that has to be ruled out: it is small and not scalar, and `Nᵀ = ε N`. -/
structure Suspect (B : ℕ) (ε : 𝔽 p) (N : Table p n) : Prop where
  small : ∀ i j, N i j ∈ smallResidues p B
  symmetric : Nᵀ = ε • N
  nonscalar : ∀ c : 𝔽 p, N ≠ c • 1

theorem Suspect.mirrored (h : Suspect B ε N) : Mirrored (smallResidues p B) (ε * ·) N :=
  ⟨fun i j _ => h.small i j, fun i j _ => congrFun₂ h.symmetric i j⟩

theorem Suspect.minRank_ne_zero (h : Suspect B ε N) (pos : 0 < n) : minRank (weyrOf N) ≠ 0 := fun zero => by
  obtain ⟨c, scalar⟩ := exists_scalar_of_minRank_eq_zero N.vecMulLinear (by simpa) zero
  exact h.nonscalar c (ext_iff_vecMul.2 fun v => by rw [vecMul_smul, vecMul_one]; exact scalar v)

theorem preserves_add_smul_transpose (hC : SelfDual C) {X : Table p n} (preserves : C ⬝ X ≤ C) (ε : 𝔽 p) :
    C ⬝ (X + ε • Xᵀ) ≤ C := by
  rw [imageCode_le_iff] at preserves ⊢
  intro v hv
  rw [vecMul_add, vecMul_smul]
  refine C.add_mem (preserves v hv) (C.smul_mem ε (hC.mem_iff.2 fun u hu => ?_))
  rw [vecMul_transpose, dotProduct_mulVec, hC.dotProduct_eq_zero (preserves u hu) hv]

/-- **A self-dual code that is not rigid is preserved by a symmetric or a skew-symmetric suspect.** -/
theorem exists_suspect (room : 2 * B < p.val) (pos : 0 < n) (hC : SelfDual C) (h : ¬Rigid B C) :
    (∃ N, Suspect B 1 N ∧ C ⬝ N ≤ C) ∨ ∃ N, Suspect B (-1) N ∧ C ⬝ N ≤ C := by
  by_contra neither
  refine h fun X small preserves => ?_
  simp only [abs_le] at small
  -- Otherwise `X + Xᵀ` and `X - Xᵀ` are both scalar modulo `p`.
  have scalar (ε : ℤ) (sign : ε = 1 ∨ ε = -1) : ∃ c : 𝔽 p, ∀ i j, (X i j + ε * X j i : 𝔽 p) = if i = j then c else 0 := by
    by_contra nonscalar
    have suspect : Suspect B (ε : 𝔽 p) (X.map Int.cast + (ε : 𝔽 p) • (X.map Int.cast)ᵀ) := by
      refine ⟨fun i j => mem_image.2 ⟨X i j + ε * X j i, mem_Icc.2 ?_, by simp⟩, ?_,
        fun c same => nonscalar ⟨c, fun i j => by simpa [Matrix.one_apply] using congrFun₂ same i j⟩⟩
      · have := small i j
        have := small j i
        rcases sign with rfl | rfl <;> omega
      · ext i j
        rcases sign with rfl | rfl <;> simp [add_comm]
    have found : ∃ N, Suspect B (ε : 𝔽 p) N ∧ C ⬝ N ≤ C := ⟨_, suspect, preserves_add_smul_transpose hC preserves _⟩
    exact neither (sign.imp (by rintro rfl; simpa using found) (by rintro rfl; simpa using found))
  obtain ⟨c, sum⟩ := scalar 1 (.inl rfl)
  obtain ⟨d, difference⟩ := scalar (-1) (.inr rfl)
  have twice (i j : Fin n) : 2 * (X i j : 𝔽 p) = if i = j then c + d else 0 := by
    have plus := sum i j
    have minus := difference i j
    push_cast at plus minus
    split_ifs at plus minus ⊢ <;> linear_combination plus + minus
  -- So `X` is scalar modulo `p`, and it is so small that it is scalar over the integers.
  have vanishes {a : ℤ} (zero : 2 * (a : 𝔽 p) = 0) (lt : |a| < p.val) : a = 0 :=
    Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p.val).1 ((mul_eq_zero.1 zero).resolve_left two_ne_zero)) lt
  refine ⟨X ⟨0, pos⟩ ⟨0, pos⟩, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  refine sub_eq_zero.1 (vanishes ?_ (abs_lt.2 ?_))
  · rw [Int.cast_sub, mul_sub, twice]
    split <;> simp [twice]
  · have := small i j
    have := small ⟨0, pos⟩ ⟨0, pos⟩
    split <;> omega

end EquivalenceEncryption.Rigidity
