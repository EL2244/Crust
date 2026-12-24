import QuantumLubyRackoff.Method.Purified
import QuantumLubyRackoff.Feistel.Cells
import Shared.LinearAlgebra.Estimates

/-! # A compressed oracle with partial entries (Section 12.1)

Against four rounds, the attacker can keep the half c of a ciphertext and erase the half d. So the ideal world, which here is
a random function, is described by databases whose entries may hold c without d. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Matrix Finset Function Shared.Quantum
open Database (size)

/-- The tables that hold `v` in the cell `x` correspond to those that hold `v'` there. -/
theorem sum_cell_eq {C V R : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V] [AddCommMonoid R]
    (x : C) (v v' : V) (f : (C → V) → R) :
    ∑ I, (if I x = v then f I else 0) = ∑ J : C → V, if J x = v' then f (update J x v) else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (update · x v') (update · x v) (by simp) (by simp) ?_ ?_ ?_ <;> intro I h <;> simp [← (mem_filter.1 h).2]

/-! ## An operator on some of the basis vectors -/

section Subspace
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {e : A → B}

/-- `U` on the basis vectors in the range of `e`, and the identity on the others. -/
def onSubspace (e : A → B) (U : Op A) : Op B := 1 + basisMap e * (U - 1) * (basisMap e)ᴴ

theorem onSubspace_inside (he : Injective e) (U : Op A) (φ : Ket B) (a : A) :
    (onSubspace e U *ᵥ φ) (e a) = (U *ᵥ fun a => φ (e a)) a := by
  have restrict : (basisMap e)ᴴ *ᵥ φ = fun a => φ (e a) := by
    ext a
    simp [mulVec, dotProduct, basisMap_apply, apply_ite (starRingEnd ℂ)]
  rw [onSubspace, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, restrict, Pi.add_apply, basisMap_mulVec_image he]
  simp [sub_mulVec]

theorem onSubspace_outside {b : B} (h : ∀ a, b ≠ e a) (U : Op A) (φ : Ket B) : (onSubspace e U *ᵥ φ) b = φ b := by
  rw [onSubspace, add_mulVec, one_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, Pi.add_apply, add_eq_left]
  exact sum_eq_zero fun a _ => by simp [basisMap_apply, h a]

theorem isUnitary_onSubspace (he : Injective e) {U : Op A} (hU : IsUnitary U) : IsUnitary (onSubspace e U) := by
  refine isIsometry_of_normSq fun φ => ?_
  simp only [normSq, ← sum_add_sum_compl (univ.map ⟨e, he⟩), sum_map, Embedding.coeFn_mk, onSubspace_inside he]
  refine congrArg₂ _ (hU.normSq_mulVec _) (sum_congr rfl fun b hb => ?_)
  rw [onSubspace_outside fun a h => by simp [h] at hb]

end Subspace

/-! ## One cell -/

variable {G : Type}

/-- A cell holds nothing, a partial entry `(c, none)`, or a complete entry `(c, some d)`. -/
abbrev Cell (G : Type) : Type := Option (G × Option G)

/-- An ideal database has a cell for each plaintext. -/
abbrev Table (G : Type) : Type := Database (G × G) (G × Option G)

def complete (y : G × G) : Cell G := some (y.1, some y.2)

theorem complete_injective : Injective (complete (G := G)) := fun _ _ h => by simpa [complete, Prod.ext_iff] using h

variable [Fintype G]

/-- `ψ` is supported on databases with at most `t` entries. -/
def SizeLE (t : ℕ) (ψ : Ket (Table G)) : Prop := ∀ I, ψ I ≠ 0 → size I ≤ t

variable [DecidableEq G]

/-- The amplitudes of the partial entries at `x` sum to zero. This is the part of validity (12.1) that the proof uses. -/
def Valid (x : G × G) (ψ : Ket (Table G)) : Prop := ∀ J, ∑ c, ψ (update J x (some (c, none))) = 0

/-- Exchanges |⊥⟩ with the uniform superposition of the |c, ⊥⟩. -/
def decompressLeft : Op (Cell G) := onSubspace (Option.map (·, none)) (compression G)

/-- Exchanges each |c, ⊥⟩ with the uniform superposition of the |c, d⟩. -/
def decompressRight : Op (Cell G) := onSubspace some (controlled fun _ => compression G)

/-- The operator F decompresses first c and then d. -/
def decompressCell : Op (Cell G) := decompressRight * decompressLeft

section Formulas
variable (φ : Ket (Cell G)) (c : G)

omit [Fintype G] [DecidableEq G] in
theorem partial_injective : Injective (Option.map (·, none) : Option G → Cell G) :=
  Option.map_injective (Prod.mk_left_injective none)

theorem decompressLeft_none : (decompressLeft *ᵥ φ) none = amplitude G * ∑ c, φ (some (c, none)) :=
  (onSubspace_inside partial_injective _ φ none).trans (compression_apply_none _)

theorem decompressLeft_partial : (decompressLeft *ᵥ φ) (some (c, none)) =
    φ (some (c, none)) + amplitude G * (φ none - amplitude G * ∑ c, φ (some (c, none))) :=
  (onSubspace_inside partial_injective _ φ (some c)).trans (compression_apply_some _ c)

theorem decompressLeft_complete (d : G) : (decompressLeft *ᵥ φ) (some (c, some d)) = φ (some (c, some d)) :=
  onSubspace_outside (by rintro (_ | _) <;> simp) _ φ

theorem decompressRight_none : (decompressRight *ᵥ φ) none = φ none := onSubspace_outside (by simp) _ φ

theorem decompressRight_some (d : Option G) :
    (decompressRight *ᵥ φ) (some (c, d)) = ∑ d', compression G d d' * φ (some (c, d')) :=
  (onSubspace_inside (Option.some_injective _) _ φ (c, d)).trans (controlled_mulVec _ _ _)

end Formulas

/-- Compresses the value of the random function at one point. -/
def embedCell : Matrix (Cell G) (G × G) ℂ := decompressCellᴴ * basisMap (complete (G := G))

/-- Compresses the random function at all points. -/
def embedTable : Matrix (Table G) (G × G → G × G) ℂ := tensorPi fun _ => embedCell

/-! ## Operators on databases -/

variable {x : G × G} {t : ℕ} {ψ : Ket (Table G)}

theorem size_update_some {J : Table G} (blank : J x = none) (y : G × Option G) :
    size (update J x (some y)) = size J + 1 := by
  rw [size, size, ← card_insert_of_notMem (a := x) (by simp [blank])]
  refine congrArg card (Finset.ext fun z => ?_)
  by_cases same : z = x <;> simp [same]

/-- Keeps the databases that have the entry `y` at `x`, and removes that entry. -/
def remove (x : G × G) (y : G × Option G) : Op (Table G) := onCell x (ketbra (ket none) (ket (some y)))

theorem remove_mulVec (x : G × G) (y : G × Option G) (ψ : Ket (Table G)) (J : Table G) :
    (remove x y *ᵥ ψ) J = if J x = none then ψ (update J x (some y)) else 0 := by
  simp [remove, onCell_mulVec, ketbra_mulVec, ket_apply]

theorem remove_empty (x : G × G) (y : G × Option G) : remove x y *ᵥ ket Database.empty = 0 := funext fun J => by
  rw [remove_mulVec, ket_of_ne fun h => by simpa [Database.empty] using congrFun h x, ite_self, Pi.zero_apply]

theorem SizeLE.remove (h : SizeLE t ψ) (x : G × G) (y : G × Option G) : SizeLE t (remove x y *ᵥ ψ) := fun J ne => by
  rw [remove_mulVec, ite_ne_right_iff] at ne
  refine le_trans (card_le_card fun z => ?_) (h _ ne.2)
  by_cases same : z = x <;> simp [same]

theorem sum_outcomeProb_remove (x : G × G) (ψ : Ket (Table G)) {E E' : Table G → Prop}
    (h : ∀ J y, J x = none → (E' (update J x (some y)) ↔ E J)) :
    ∑ y, outcomeProb (remove x y *ᵥ ψ) E = outcomeProb ψ fun I => (I x).isSome ∧ E' I := by
  classical
  have one (y) : outcomeProb (remove x y *ᵥ ψ) E = ∑ I, if I x = some y then (if E' I then ‖ψ I‖ ^ 2 else 0) else 0 := by
    rw [sum_cell_eq x (some y) none, outcomeProb_eq]
    refine sum_congr rfl fun J _ => ?_
    by_cases blank : J x = none <;> simp [remove_mulVec, blank, h]
  rw [sum_congr rfl fun y _ => one y, sum_comm, outcomeProb_eq]
  exact sum_congr rfl fun I _ => by cases I x <;> simp

theorem sum_normSq_remove (x : G × G) (ψ : Ket (Table G)) :
    ∑ y, normSq (remove x y *ᵥ ψ) = outcomeProb ψ fun I => (I x).isSome := by
  simpa using sum_outcomeProb_remove (E := fun _ => True) (E' := fun _ => True) x ψ (by simp)

theorem sum_normSq_remove_le (x : G × G) (ψ : Ket (Table G)) : ∑ y, normSq (remove x y *ᵥ ψ) ≤ normSq ψ :=
  (sum_normSq_remove x ψ).trans_le (outcomeProb_le_normSq _ _)

/-- `T` does not act on the cell `x`. -/
def Ignores (x : G × G) (T : Op (Table G)) : Prop := ∀ U, Commute T (onCell x U)

theorem ignores_remove {x' : G × G} (h : x' ≠ x) (y : G × Option G) : Ignores x (remove x' y) := onCell_comm h _

theorem ignores_sum {s : Finset G} {T : G → Op (Table G)} (h : ∀ ℓ ∈ s, Ignores x (T ℓ)) : Ignores x (∑ ℓ ∈ s, T ℓ) :=
  fun U => Commute.sum_left _ _ _ fun ℓ hℓ => h ℓ hℓ U

/-! ## The databases describe the random function exactly -/

variable [Nonempty G]

omit [DecidableEq G] in
theorem amplitude_ne_zero : amplitude G ≠ 0 := by simp [amplitude]

theorem isUnitary_decompressCell : IsUnitary (decompressCell (G := G)) :=
  (isUnitary_onSubspace (Option.some_injective _) (isIsometry_controlled fun _ => isUnitary_compression)).mul
    (isUnitary_onSubspace partial_injective isUnitary_compression)

theorem isIsometry_embedCell : IsIsometry (embedCell (G := G)) :=
  isUnitary_decompressCell.conjTranspose.mul (isIsometry_basisMap complete_injective)

theorem isIsometry_embedTable : IsIsometry (embedTable (G := G)) := isIsometry_tensorPi fun _ => isIsometry_embedCell

theorem embedCell_uniform : embedCell *ᵥ uniformKet (G × G) = ket none := by
  have uniform : basisMap complete *ᵥ uniformKet (G × G) = decompressCell *ᵥ ket none := by
    rw [decompressCell, ← mulVec_mulVec]
    have right (φ : Ket (Cell G)) (c d) :
        (decompressRight *ᵥ φ) (some (c, d)) = (compression G *ᵥ fun d => φ (some (c, d))) d := decompressRight_some φ c d
    ext (_ | ⟨c, _ | d⟩) <;> simp only [right, decompressRight_none, compression_apply_none, compression_apply_some,
      decompressLeft_none, decompressLeft_partial, decompressLeft_complete]
    · simp [mulVec, dotProduct, basisMap_apply, complete, ket_apply]
    · simp [mulVec, dotProduct, basisMap_apply, complete, ket_apply]
    · refine (basisMap_mulVec_image complete_injective _ (c, d)).trans ?_
      rw [uniformKet, Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
      simp [ket_apply, amplitude]
  rw [embedCell, ← mulVec_mulVec, uniform, mulVec_mulVec, isUnitary_decompressCell.conjTranspose_mul, one_mulVec]

/-- The ideal world starts from the empty database. -/
theorem embedTable_uniform : embedTable *ᵥ uniformKet (G × G → G × G) = ket Database.empty := by
  have product : uniformKet (G × G → G × G) = fun ω => ∏ x, uniformKet (G × G) (ω x) := by
    ext ω
    simp only [uniformKet, Fintype.card_fun, Nat.cast_pow, Real.sqrt_pow (Nat.cast_nonneg _), prod_const, card_univ, ← inv_pow,
      Complex.ofReal_pow]
  rw [product, embedTable, tensorPi_mulVec_prod _ fun _ => uniformKet (G × G), embedCell_uniform]
  ext I
  simp only [ket_apply, prod_ite_zero, prod_const_one, mem_univ, true_implies, funext_iff, Database.empty]

/-- After `t` queries the databases have at most `t` entries. -/
theorem sizeLE_embedTable {φ : Ket (G × G → G × G)} (h : DegreeLE id t φ) : SizeLE t (embedTable *ᵥ φ) := by
  induction h with
  | const t c =>
    have multiple : (fun _ => c) = (c * (√(Fintype.card (G × G → G × G)) : ℝ)) • uniformKet (G × G → G × G) := by
      ext ω
      rw [Pi.smul_apply, uniformKet, smul_eq_mul, mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne', Complex.ofReal_one, mul_one]
    intro I ne
    rw [multiple, mulVec_smul, embedTable_uniform] at ne
    simp [not_imp_comm.1 ket_of_ne (right_ne_zero_of_mul ne)]
  | @add t φ φ' _ _ hφ hφ' =>
    intro I ne
    rw [← Pi.add_def, mulVec_add, Pi.add_apply] at ne
    by_cases zero : (embedTable *ᵥ φ) I = 0
    · exact hφ' I (by rwa [zero, zero_add] at ne)
    · exact hφ I zero
  | @test t φ x y _ ih =>
    -- A test of the value at `x` becomes an operator on the cell `x`.
    have test : (fun ω : G × G → G × G => if id ω x = y then φ ω else 0) = onCell x (proj (· = y)) *ᵥ φ := by
      ext ω
      rw [onCell_mulVec, proj_mulVec, update_eq_self]
      rfl
    have move (U : Op (G × G)) :
        embedTable (G := G) * onCell x U =
          onCell x (embedCell (G := G) * U * (embedCell (G := G))ᴴ) * embedTable (G := G) := by
      simp only [embedTable, onCell_eq_tensorPi, tensorPi_mul]
      refine congrArg tensorPi (funext fun z => ?_)
      split_ifs <;> simp [Matrix.mul_assoc, isIsometry_embedCell.conjTranspose_mul]
    intro I ne
    rw [test, mulVec_mulVec, move, ← mulVec_mulVec] at ne
    obtain ⟨v, hv⟩ := exists_of_onCell_mulVec_ne_zero ne
    simpa using (Database.size_update_le (update I x v) x (I x)).trans (Nat.succ_le_succ (ih _ hv))

variable {T : Op (Table G)}

/-- Once the cell `x` is decompressed, it holds the true answer, whatever has been done to the other cells. -/
theorem Ignores.holds_answer (hT : Ignores x T) {I : Table G} {ω : G × G → G × G}
    (h : (onCell x decompressCell *ᵥ T *ᵥ embedTable *ᵥ ket ω) I ≠ 0) : I x = complete (ω x) := by
  have fixed : onCell x (proj (· = complete (ω x))) *ᵥ onCell x decompressCell *ᵥ embedTable *ᵥ ket ω =
      onCell x decompressCell *ᵥ embedTable *ᵥ ket ω := by
    ext J
    rw [onCell_mulVec, proj_mulVec, update_eq_self, ite_eq_left_iff, mulVec_mulVec, mulVec_ket, embedTable,
      onCell_eq_tensorPi, tensorPi_mul]
    refine fun ne => (prod_eq_zero (mem_univ x) ?_).symm
    simp only [ite_true, embedCell, ← Matrix.mul_assoc, isUnitary_decompressCell.mul_conjTranspose, Matrix.one_mul]
    exact ite_eq_right ne
  have swap (U : Op (Cell G)) (χ : Ket (Table G)) : T *ᵥ onCell x U *ᵥ χ = onCell x U *ᵥ T *ᵥ χ := by
    rw [mulVec_mulVec, (hT U).eq, ← mulVec_mulVec]
  rw [← swap, ← fixed, swap, onCell_mulVec, proj_mulVec] at h
  exact (ite_ne_right_iff.1 h).1

theorem Ignores.valid (hT : Ignores x T) (φ : Ket (G × G → G × G)) : Valid x (T *ᵥ embedTable *ᵥ φ) := fun J => by
  have zero : (onCell x decompressCell *ᵥ T *ᵥ embedTable *ᵥ φ) (update J x none) = 0 := by
    rw [← sum_smul_ket φ]
    simp only [mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply]
    exact sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (not_not.1 fun ne => by simpa [complete] using hT.holds_answer ne)
  rw [onCell_mulVec_update, decompressCell, ← mulVec_mulVec, decompressRight_none, decompressLeft_none] at zero
  exact (mul_eq_zero.1 zero).resolve_left amplitude_ne_zero

end QuantumLubyRackoff.Four
