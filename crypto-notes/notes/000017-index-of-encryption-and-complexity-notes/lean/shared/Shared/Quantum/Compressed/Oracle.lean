import Shared.Quantum.Compressed.Cells
import Shared.Quantum.Compressed.Hybrid
import Shared.Quantum.Compressed.Purified

/-! # The compressed oracle is a random function

It is the purified random function with every cell compressed. A query changes only the cell that it names, so after `t` queries
the database has at most `t` entries. (Zhandry, *How to record quantum queries*, 2019.) -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
open scoped Kronecker
variable {X Y Out : Type} [Fintype X]

/-! ## The size of a database -/

@[simp] theorem Database.size_empty : (Database.empty : Database X Y).size = 0 := by simp [size, Database.empty]

variable [DecidableEq X]

theorem Database.size_update_le (D : Database X Y) (x : X) (c : Option Y) : Database.size (update D x c) ≤ D.size + 1 := by
  refine (card_le_card fun z hz => ?_).trans (card_insert_le x _)
  by_cases h : z = x
  · simp [h]
  · simpa [h] using hz

variable [Fintype Y] [DecidableEq Y]

/-! ## One query -/

/-- Writes a function into a database and compresses every cell. -/
def compressTable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq Y] : Matrix (Database X Y) (X → Y) ℂ :=
  tensorPi fun _ => compressValue Y

theorem isIsometry_compressTable [Nonempty Y] : IsIsometry (compressTable X Y) :=
  isIsometry_tensorPi fun _ => isIsometry_compressValue

/-- The uniform superposition of all functions becomes the empty database. -/
theorem compressTable_mulVec_uniformKet [Nonempty Y] : compressTable X Y *ᵥ uniformKet (X → Y) = ket Database.empty := by
  have root : √((Fintype.card Y : ℝ) ^ Fintype.card X) = √(Fintype.card Y) ^ Fintype.card X := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _), ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  have product : uniformKet (X → Y) = fun H => ∏ x, uniformKet Y (H x) := by ext H; simp [uniformKet, root]
  rw [product, compressTable, tensorPi_mulVec_prod _ fun _ => uniformKet Y, compressValue_mulVec_uniformKet]
  ext D
  by_cases h : D = Database.empty
  · subst h; exact (prod_eq_one fun _ _ => ket_self _).trans (ket_self _).symm
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    rw [ket_of_ne h]
    exact prod_eq_zero (mem_univ x) (ket_of_ne hx)

theorem compressQueried_mulVec (φ : Ket ((X × Y) × Database X Y)) (z : (X × Y) × Database X Y) :
    (compressQueried X Y *ᵥ φ) z = (onCell z.1.1 (compression Y) *ᵥ fun D => φ (z.1, D)) z.2 := controlled_mulVec _ _ _

theorem isUnitary_compressQueried [Nonempty Y] : IsUnitary (compressQueried X Y) :=
  isIsometry_controlled fun q => isUnitary_compression.onCell q.1

variable [AddCommGroup Y]

theorem readDatabase_mulVec (φ : Ket ((X × Y) × Database X Y)) (z : (X × Y) × Database X Y) :
    (readDatabase X Y *ᵥ φ) z = φ ((z.1.1, z.1.2 - (z.2 z.1.1).getD 0), z.2) := by
  let e : Equiv.Perm ((X × Y) × Database X Y) := ⟨fun p => ((p.1.1, p.1.2 + (p.2 p.1.1).getD 0), p.2),
    fun p => ((p.1.1, p.1.2 - (p.2 p.1.1).getD 0), p.2), fun p => by simp, fun p => by simp⟩
  rw [show readDatabase X Y = basisMap e from rfl, basisMap_equiv_mulVec]
  rfl

theorem isUnitary_readDatabase : IsUnitary (readDatabase X Y) :=
  isIsometry_basisMap (LeftInverse.injective
    (g := fun p : (X × Y) × Database X Y => ((p.1.1, p.1.2 - (p.2 p.1.1).getD 0), p.2)) fun p => by simp)

theorem isUnitary_compressedQuery : IsUnitary (compressedQuery X Y) :=
  (isUnitary_compressQueried.mul isUnitary_readDatabase).mul isUnitary_compressQueried

/-- A query changes only the response register and the cell that it names. -/
theorem exists_of_compressedQuery_mulVec_ne_zero {φ : Ket ((X × Y) × Database X Y)} {z : (X × Y) × Database X Y}
    (h : (compressedQuery X Y *ᵥ φ) z ≠ 0) : ∃ y c, φ ((z.1.1, y), update z.2 z.1.1 c) ≠ 0 := by
  rw [compressedQuery, ← mulVec_mulVec, ← mulVec_mulVec, compressQueried_mulVec] at h
  obtain ⟨c, h⟩ := exists_of_onCell_mulVec_ne_zero h
  rw [readDatabase_mulVec, compressQueried_mulVec] at h
  obtain ⟨c', h⟩ := exists_of_onCell_mulVec_ne_zero h
  simp only [update_idem] at h
  exact ⟨_, c', h⟩

/-- A query in the Fourier basis. If the response register holds a character `χ`, then it stays as it is, and the decompressed cell
is multiplied by the inverse of `χ`. -/
theorem compressedQuery_mulVec_character (x : X) {χ : Y → ℂ} (hχ : ∀ a b, χ (a + b) = χ a * χ b) (ψ : Ket (Database X Y)) :
    compressedQuery X Y *ᵥ tensor (tensor (ket x) χ) ψ = tensor (tensor (ket x) χ)
      (onCell x (compression Y * diagonal (fun c : Option Y => χ (-c.getD 0)) * compression Y) *ᵥ ψ) := by
  have compress (ψ : Ket (Database X Y)) : compressQueried X Y *ᵥ tensor (tensor (ket x) χ) ψ =
      tensor (tensor (ket x) χ) (onCell x (compression Y) *ᵥ ψ) := by
    ext z
    refine ((compressQueried_mulVec _ z).trans (congrFun (mulVec_smul _ (tensor (ket x) χ z.1) ψ) z.2)).trans ?_
    by_cases h : z.1.1 = x <;> simp [ket_def, h]
  have read (ψ : Ket (Database X Y)) : readDatabase X Y *ᵥ tensor (tensor (ket x) χ) ψ =
      tensor (tensor (ket x) χ) (onCell x (diagonal fun c : Option Y => χ (-c.getD 0)) *ᵥ ψ) := by
    ext z
    by_cases h : z.1.1 = x <;>
      simp [readDatabase_mulVec, onCell_mulVec, mulVec_diagonal, ket_def, h, sub_eq_add_neg, hχ, mul_assoc]
  simp only [compressedQuery, ← onCell_mul, ← mulVec_mulVec, compress, read]

/-- Compressing every cell turns a query to the purified function into a compressed query. -/
theorem compressTable_intertwines :
    (1 : Op (X × Y)) ⊗ₖ compressTable X Y * blockDiagonal (standardOracle (X := X) (Y := Y)) =
      compressedQuery X Y * (1 : Op (X × Y)) ⊗ₖ compressTable X Y := by
  refine ext_ket fun ⟨⟨x, y⟩, H⟩ => ?_
  have purified : blockDiagonal (standardOracle (X := X) (Y := Y)) *ᵥ ket ((x, y), H) = ket ((x, y + H x), H) := by
    ext ⟨q, G⟩
    by_cases h : G = H <;> simp [blockDiagonal_apply, standardOracle, basisMap_apply, ket_apply, h]
  have compress (y : Y) (ψ : Ket (Database X Y)) :
      compressQueried X Y *ᵥ tensor (ket (x, y)) ψ = tensor (ket (x, y)) (onCell x (compression Y) *ᵥ ψ) := by
    ext z
    refine ((compressQueried_mulVec _ z).trans (congrFun (mulVec_smul _ (ket (x, y) z.1) ψ) z.2)).trans ?_
    by_cases h : z.1 = (x, y) <;> simp [ket_def, h]
  -- Once it is decompressed, cell `x` holds `H x`.
  have holds (D : Database X Y) (hD : D x ≠ some (H x)) : (onCell x (compression Y) *ᵥ compressTable X Y *ᵥ ket H) D = 0 := by
    rw [mulVec_mulVec, mulVec_ket, onCell_eq_tensorPi, compressTable, tensorPi_mul]
    exact prod_eq_zero (mem_univ x) (by simp [compressValue, ← Matrix.mul_assoc, basisMap_apply, hD])
  have read (ψ : Ket (Database X Y)) (hψ : ∀ D, D x ≠ some (H x) → ψ D = 0) :
      readDatabase X Y *ᵥ tensor (ket (x, y)) ψ = tensor (ket (x, y + H x)) ψ := by
    ext ⟨⟨x', y'⟩, D⟩
    by_cases hD : D x = some (H x)
    · by_cases h : x' = x <;> simp [readDatabase_mulVec, ket_def, h, hD, sub_eq_iff_eq_add]
    · simp [readDatabase_mulVec, hψ D hD]
  rw [← mulVec_mulVec, purified, compressedQuery, ← tensor_ket, ← tensor_ket (x, y)]
  simp only [← mulVec_mulVec, kronecker_mulVec_tensor, one_mulVec]
  rw [compress, read _ holds, compress, mulVec_mulVec _ (onCell x _) (onCell x _), onCell_mul, compression_mul_self,
    onCell_one, one_mulVec]

/-! ## A whole run -/

/-- The compressed oracle: the memory is a database, which starts empty. -/
@[reducible] def compressedOracle (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] :
    StatefulOracle (X × Y) where
  Memory := Database X Y
  start := ket Database.empty
  call _ := compressedQuery X Y

theorem isValid_compressedOracle : (compressedOracle X Y).IsValid := ⟨isState_ket _, fun _ => isUnitary_compressedQuery⟩

theorem compressedOracle_staysIn : (compressedOracle X Y).StaysIn fun t => basisSpan fun D : Database X Y => D.size ≤ t := by
  refine ⟨fun D hD => ket_of_ne fun e => hD (by simp [e]), fun t φ hφ => memoryIn_basisSpan.2 fun z hz => ?_⟩
  obtain ⟨y, c, h⟩ := exists_of_compressedQuery_mulVec_ne_zero hz
  have := Database.size_update_le (update z.2 z.1.1 c) z.1.1 (z.2 z.1.1)
  rw [update_idem, update_eq_self] at this
  exact this.trans (Nat.succ_le_succ (memoryIn_basisSpan.1 hφ _ h))

namespace QueryAlgorithm
variable (A : QueryAlgorithm (X × Y) Out)

theorem jointState_compressed (t : ℕ) : A.jointState (compressedOracle X Y) t =
    (1 : Op ((X × Y) × A.Work)) ⊗ₖ compressTable X Y *ᵥ A.jointState (purifiedOracle (lawKet (unif (X → Y))) standardOracle) t :=
  A.jointState_of_intertwines (S := purifiedOracle (lawKet (unif (X → Y))) standardOracle) (S' := compressedOracle X Y)
    ((congrArg _ lawKet_unif).trans compressTable_mulVec_uniformKet) (fun _ => compressTable_intertwines) t

/-- **The compressed oracle cannot be told from a uniformly random function.** -/
theorem probAgainst_compressed (E : Out → Prop) :
    A.probAgainst (compressedOracle X Y) E = (unif (X → Y)).ex fun H => A.prob (standardOracle H) E := by
  rw [← A.probAgainst_purified, probAgainst, jointState_compressed]
  exact isIsometry_compressTable.outcomeProb_fst _ fun r => E (A.output r)

/-- After `t` queries the database has at most `t` entries. -/
theorem size_le_of_jointState_ne_zero {t : ℕ} {z : ((X × Y) × A.Work) × Database X Y}
    (h : A.jointState (compressedOracle X Y) t z ≠ 0) : z.2.size ≤ t :=
  memoryIn_basisSpan.1 (A.memoryIn_jointState compressedOracle_staysIn t) z h

end QueryAlgorithm

end Shared.Quantum
