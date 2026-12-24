import RigidMatrices.BitVec
import RigidMatrices.Decomposition.Sparse

/-!
# Thin factors side by side

The indices are divided into `k = 2 ^ κ` blocks according to their lowest bits. A square matrix `X` holds `k` thin left
factors, one in each block of columns, and a square matrix `Y` holds `k` right factors. Their `k` products are the
matrices `X Δ σ Y`, where `Δ σ` keeps block `σ`. Multiplying by a block diagonal matrix acts on all the factors at once.
The paper calls `X` and `Y` the concatenations of the factors.
-/

noncomputable section

namespace RigidMatrices.Round

open Finset Matrix

variable {R : Type} [CommRing R] {N κ : ℕ}

/-- The diagonal matrix that keeps block `σ`. -/
def Δ (σ : BitVec κ) : Square N R := diagonal fun u => if BitVec.ofNat κ u = σ then 1 else 0

theorem sum_Δ : ∑ σ : BitVec κ, (Δ σ : Square N R) = 1 := by
  ext u v
  by_cases h : u = v <;> simp [Δ, Matrix.sum_apply, Matrix.one_apply, h]

theorem Δ_mul_Δ (σ σ' : BitVec κ) : (Δ σ * Δ σ' : Square N R) = if σ = σ' then Δ σ else 0 := by
  rw [Δ, Δ, diagonal_mul_diagonal, ← diagonal_zero, ← apply_ite diagonal]
  congr 1
  ext u
  by_cases h : σ = σ' <;> by_cases h' : BitVec.ofNat κ u = σ' <;> simp [h, h', Ne.symm]

@[simp] theorem transpose_Δ (σ : BitVec κ) : (Δ σ : Square N R)ᵀ = Δ σ := diagonal_transpose _

theorem sparse_Δ (σ : BitVec κ) : Sparse 1 (Δ σ : Square N R) := .diagonal _

/-- A product of thin factors has low rank. -/
theorem rank_Δ_le {K : Type} [Field K] (σ : BitVec κ) (dvd : 2 ^ κ ∣ N) : (Δ σ : Square N K).rank ≤ N / 2 ^ κ := by
  classical
  rw [Δ, rank_diagonal, Fintype.card_subtype, ← card_range (N / 2 ^ κ)]
  refine card_le_card_of_injOn (·.val / 2 ^ κ) (fun u _ => ?_) fun u hu v hv same => ?_
  · simpa using Nat.div_lt_div_of_lt_of_dvd dvd u.2
  · have low : BitVec.ofNat κ u = BitVec.ofNat κ v := by simp_all
    exact Fin.ext (Nat.ext_div_mod same (congrArg BitVec.toNat low))

/-! ## Block diagonal matrices -/

/-- The diagonal matrix that keeps the indices whose bit `i` is set. -/
def bitMask (i : ℕ) : Square N R := diagonal fun u => if u.val.testBit i then 1 else 0

/-- A matrix is block diagonal if it commutes with `κ` masks. So this takes only `log k` equations to say. -/
def BlockDiagonal (κ : ℕ) (P : Square N R) : Prop := ∀ i : Fin κ, bitMask i * P = P * bitMask i

theorem blockDiagonal_iff {P : Square N R} :
    BlockDiagonal κ P ↔ ∀ u v, P u v ≠ 0 → BitVec.ofNat κ u = BitVec.ofNat κ v := by
  have entry (i : ℕ) (u v : Fin N) : (bitMask i * P : Square N R) u v = (P * bitMask i : Square N R) u v ↔
      (P u v ≠ 0 → u.val.testBit i = v.val.testBit i) := by
    simp only [bitMask, diagonal_mul, mul_diagonal]
    cases u.val.testBit i <;> cases v.val.testBit i <;> simp [eq_comm]
  refine ⟨fun h u v nonzero => BitVec.eq_of_getLsbD_eq fun i lt => ?_, fun h i => Matrix.ext fun u v => ?_⟩
  · rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, (entry i u v).1 (congrFun₂ (h ⟨i, lt⟩) u v) nonzero]
  · refine (entry i u v).2 fun nonzero => ?_
    simpa only [BitVec.getLsbD_ofNat, i.2, decide_true, Bool.true_and] using congrArg (·.getLsbD i) (h u v nonzero)

theorem BlockDiagonal.commute {P : Square N R} (h : BlockDiagonal κ P) (σ : BitVec κ) : P * Δ σ = Δ σ * P := by
  ext u v
  by_cases zero : P u v = 0
  · simp [Δ, zero]
  · simp [Δ, blockDiagonal_iff.1 h u v zero]

/-- The block diagonal matrix that takes its block `σ` from `Q σ`. -/
def ofBlocks (Q : BitVec κ → Square N R) : Square N R := ∑ σ, Δ σ * Q σ * Δ σ

theorem blockDiagonal_ofBlocks (Q : BitVec κ → Square N R) : BlockDiagonal κ (ofBlocks Q) := by
  refine blockDiagonal_iff.2 fun u v nonzero => ?_
  rw [ofBlocks, Matrix.sum_apply] at nonzero
  obtain ⟨σ, -, term⟩ := exists_ne_zero_of_sum_ne_zero nonzero
  have row : BitVec.ofNat κ u = σ := of_not_not fun out => term (by simp [Δ, out])
  have column : BitVec.ofNat κ v = σ := of_not_not fun out => term (by simp [Δ, out])
  rw [row, column]

theorem ofBlocks_mul_Δ (Q : BitVec κ → Square N R) (σ : BitVec κ) : ofBlocks Q * Δ σ = Δ σ * Q σ * Δ σ := by
  simp [ofBlocks, Finset.sum_mul, mul_assoc, Δ_mul_Δ]

/-! ## Room in the blocks -/

/-- Disjoint sets of columns, indexed by `C`, one for each `i : I` in each block. The matrix `select (i, σ)` picks them
out. -/
structure Slots (R : Type) [CommRing R] (N κ : ℕ) (I C : Type) [DecidableEq I] [DecidableEq C] where
  select : I × BitVec κ → Matrix (Fin N) C R
  sparse : ∀ a, Sparse 1 (select a)
  inside : ∀ i σ, (Δ σ : Square N R) * select (i, σ) = select (i, σ)
  orthogonal : ∀ a b, (select a)ᵀ * select b = if a = b then 1 else 0

namespace Slots

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- There are such sets whenever they fit. -/
theorem nonempty (room : 2 ^ κ * (Fintype.card I * Fintype.card C) ≤ N) : Nonempty (Slots R N κ I C) := by
  let number := Fintype.equivFinOfCardEq (Fintype.card_prod I C)
  let place (p : (I × BitVec κ) × C) : Fin N := ⟨p.1.2.toNat + 2 ^ κ * number (p.1.1, p.2), by
    have := Nat.mul_le_mul_left (2 ^ κ) (number (p.1.1, p.2)).2
    have := p.1.2.isLt
    rw [Nat.mul_succ] at *
    omega⟩
  have block (p) : BitVec.ofNat κ (place p) = p.1.2 := BitVec.eq_of_toNat_eq (by simp [place])
  have injective : Function.Injective place := by
    rintro ⟨⟨i, σ⟩, c⟩ ⟨⟨i', σ'⟩, c'⟩ same
    obtain rfl : σ = σ' := (block ((i, σ), c)).symm.trans (by rw [same, block])
    have high := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos κ) (Nat.add_left_cancel (Fin.mk.inj same))
    simpa using number.injective (Fin.ext high)
  clear_value place
  refine ⟨fun a => of fun u c => if u = place (a, c) then 1 else 0, fun a => ⟨fun u => ?_, fun c => ?_⟩, fun i σ => ?_,
    fun a b => ?_⟩
  · refine ⟨univ.filter fun c : C => u = place (a, c), card_le_one.2 fun c hc c' hc' => ?_,
      fun c out => ite_eq_right (by simpa using out)⟩
    exact congrArg Prod.snd (injective ((mem_filter.1 hc).2.symm.trans (mem_filter.1 hc').2))
  · exact ⟨{place (a, c)}, by simp, fun u out => ite_eq_right (by simpa using out)⟩
  · ext u c
    by_cases h : u = place ((i, σ), c) <;> simp [Δ, h, block]
  · ext c c'
    by_cases h : a = b <;> simp [Matrix.mul_apply, injective.eq_iff, h, Matrix.one_apply, eq_comm]

variable (J : Slots R N κ I C)

omit [Fintype I] [Fintype C] in
theorem inside_transpose (i : I) (σ : BitVec κ) : (J.select (i, σ))ᵀ * (Δ σ : Square N R) = (J.select (i, σ))ᵀ := by
  rw [← transpose_Δ, ← transpose_mul, J.inside]

/-- The left factors `A a`, side by side. -/
def sideBySide (A : I × BitVec κ → Matrix (Fin N) C R) : Square N R := ∑ a, A a * (J.select a)ᵀ

/-- The right factors `B a`, on top of each other. -/
def stacked (B : I × BitVec κ → Matrix C (Fin N) R) : Square N R := ∑ a, J.select a * B a

theorem sideBySide_mul_select (A : I × BitVec κ → Matrix (Fin N) C R) (a) : J.sideBySide A * J.select a = A a := by
  rw [sideBySide, Matrix.sum_mul, sum_eq_single a] <;> simp +contextual [Matrix.mul_assoc, J.orthogonal]

theorem select_mul_stacked (B : I × BitVec κ → Matrix C (Fin N) R) (a) : (J.select a)ᵀ * J.stacked B = B a := by
  rw [stacked, Matrix.mul_sum, sum_eq_single a (fun b _ ne => by simp [← Matrix.mul_assoc, J.orthogonal, ne.symm])] <;>
    simp [← Matrix.mul_assoc, J.orthogonal]

/-- The projection onto the columns that belong to `i`. -/
def keep (i : I) : Square N R := ofBlocks fun σ => J.select (i, σ) * (J.select (i, σ))ᵀ

/-- The two square matrices hold all the products `A a * B a`. -/
theorem product (A : I × BitVec κ → Matrix (Fin N) C R) (B : I × BitVec κ → Matrix C (Fin N) R) (i : I) (σ : BitVec κ) :
    J.sideBySide A * J.keep i * Δ σ * J.stacked B = A (i, σ) * B (i, σ) := by
  rw [mul_assoc _ (J.keep i), keep, ofBlocks_mul_Δ, ← Matrix.mul_assoc (Δ σ), J.inside, Matrix.mul_assoc (J.select _),
    J.inside_transpose, ← Matrix.mul_assoc, J.sideBySide_mul_select, Matrix.mul_assoc, J.select_mul_stacked]

end Slots

end RigidMatrices.Round
