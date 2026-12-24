import AESIndependence.AES.Field
import AESIndependence.Definitions.AESLike

/-!
# The components of AES meet the hypotheses of Theorem 7.6

Its S-box is inversion followed by an affine map, MixColumns is an MDS matrix over the field of bytes, and under
ShiftRows every input column meets every output column.
-/

noncomputable section
namespace AESIndependence.AES
open Equiv Matrix

/-- A byte as an element of the field. -/
def byte (x : Byte) : GF256 := x

/-! ## The S-box -/

theorem linear_xor (x y : Byte) : linear (x ^^^ y) = linear x ^^^ linear y := by
  have rotate (k : ℕ) : (x ^^^ y).rotateLeft k = x.rotateLeft k ^^^ y.rotateLeft k := by
    ext i
    simp only [BitVec.getElem_xor, BitVec.getElem_rotateLeft]
    split <;> rfl
  simp only [linear, rotate]
  ac_rfl

theorem linear_fourth : ∀ x, linear (linear (linear (linear x))) = x := forall_byte (by decide +kernel)

def linearEquiv : GF256 ≃+ GF256 :=
  ⟨⟨linear, fun x => linear (linear (linear x)), linear_fourth, linear_fourth⟩, linear_xor⟩

def sboxPerm : Perm GF256 := (Equiv.inv GF256).trans (linearEquiv.toEquiv.trans (addKey (byte 0x63)))

theorem sbox_eq (x : Byte) : byte (sbox x) = sboxPerm (byte x) := by rw [sbox, inv_eq_inverseTable]; rfl

theorem sbox_isInversionThenAffine : IsInversionThenAffine sboxPerm := ⟨linearEquiv, byte 0x63, fun _ => rfl⟩

/-! ## MixColumns -/

def matrix : Matrix (Fin 4) (Fin 4) GF256 := of fun i j => byte ([2, 3, 1, 1].getD (j - i).val 0)

def inverseMatrix : Matrix (Fin 4) (Fin 4) GF256 := of fun i j => byte ([14, 11, 13, 9].getD (j - i).val 0)

theorem matrix_inverse : inverseMatrix * matrix = 1 ∧ matrix * inverseMatrix = 1 := by
  simp only [← Matrix.ext_iff, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  decide +kernel

def mixColumn : (Fin 4 → GF256) ≃+ (Fin 4 → GF256) where
  toFun v := matrix *ᵥ v
  invFun v := inverseMatrix *ᵥ v
  left_inv v := by simp only [mulVec_mulVec, matrix_inverse.1, one_mulVec]
  right_inv v := by simp only [mulVec_mulVec, matrix_inverse.2, one_mulVec]
  map_add' := mulVec_add matrix

theorem mixColumn_apply (v : Fin 4 → GF256) (i : Fin 4) :
    mixColumn v i = byte 2 * v i + byte 3 * v (i + 1) + v (i + 2) + v (i + 3) := by
  refine (Equiv.sum_comp (Equiv.addLeft i) fun j => matrix i j * v j).symm.trans ?_
  simp only [Fin.sum_univ_four, matrix, of_apply, Equiv.coe_addLeft, add_sub_cancel_left]
  show byte 2 * v (i + 0) + byte 3 * v (i + 1) + 1 * v (i + 2) + 1 * v (i + 3) = _
  rw [add_zero, one_mul, one_mul]

theorem mixColumn_isFieldLinear : IsFieldLinear mixColumn := mulVec_smul matrix

/-- The minors of size one and three are the entries of the matrix and of its inverse. Those of size two are
computed. -/
theorem mixColumn_isMDS : IsMDS mixColumn := by
  have entries (i j) : matrix i j ≠ 0 ∧ inverseMatrix i j ≠ 0 :=
    (by decide +kernel : ∀ p : Fin 4 × Fin 4, matrix p.1 p.2 ≠ 0 ∧ inverseMatrix p.1 p.2 ≠ 0) (i, j)
  have minors : ∀ i i', i ≠ i' → ∀ j j', j ≠ j' → matrix i j * matrix i' j' ≠ matrix i j' * matrix i' j := by
    decide +kernel
  have restrict (A : Matrix (Fin 4) (Fin 4) GF256) {J : Finset (Fin 4)} {v} (hv : ∀ j ∉ J, v j = 0) (i) :
      ∑ j ∈ J, A i j * v j = (A *ᵥ v) i :=
    Finset.sum_subset J.subset_univ fun j _ hj => by rw [hv j hj, mul_zero]
  intro I J square v hv hMv
  have rows (i) (hi : i ∈ I) : ∑ j ∈ J, matrix i j * v j = 0 := (restrict matrix hv i).trans (hMv i hi)
  suffices ∀ j ∈ J, v j = 0 from funext fun j => (em (j ∈ J)).elim (this j) (hv j)
  have size : J.card ≤ 4 := by simpa using J.card_le_univ
  obtain h | h | h | h | h : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 ∨ J.card = 3 ∨ J.card = 4 := by omega
  · simp [Finset.card_eq_zero.1 h]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (square.trans h)
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h
    simpa [(entries i j).1] using rows
  · obtain ⟨i, i', hi, rfl⟩ := Finset.card_eq_two.1 (square.trans h)
    obtain ⟨j, j', hj, rfl⟩ := Finset.card_eq_two.1 h
    have det := sub_ne_zero.2 (minors i i' hi j j' hj)
    simp only [Finset.sum_pair hj, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at rows ⊢
    exact ⟨mul_left_cancel₀ det (by linear_combination matrix i' j' * rows.1 - matrix i j' * rows.2),
      mul_left_cancel₀ det (by linear_combination matrix i j * rows.2 - matrix i' j * rows.1)⟩
  · obtain ⟨i, hi⟩ := (Finset.card_eq_one (s := Iᶜ)).1 (by simp [Finset.card_compl, square, h])
    obtain ⟨j, hj⟩ := (Finset.card_pos (s := Jᶜ)).1 (by simp [Finset.card_compl, h])
    have back (j) : inverseMatrix j i * mixColumn v i = v j := by
      have := restrict inverseMatrix (J := Iᶜ) (v := mixColumn v) (by simpa using hMv) j
      rw [hi, Finset.sum_singleton] at this
      exact this.trans (congrFun (mixColumn.symm_apply_apply v) j)
    have zero := (mul_eq_zero.1 ((back j).trans (hv j (Finset.mem_compl.1 hj)))).resolve_left (entries j i).2
    exact fun j _ => by rw [← back, zero, mul_zero]
  · obtain rfl := I.eq_univ_of_card (by simp [square, h])
    have : v = 0 := mixColumn.injective ((funext fun i => hMv i (Finset.mem_univ i)).trans (map_zero mixColumn).symm)
    simp [this]

/-! ## ShiftRows -/

/-- Row `i` moves `i` columns to the left. -/
def shift : Perm (Fin 4 × Fin 4) :=
  ⟨fun p => (p.1 - p.2, p.2), fun p => (p.1 + p.2, p.2), fun _ => by simp, fun _ => by simp⟩

theorem shift_connected : Connected shift := fun p q =>
  .tail (b := (p.1, q.1 + q.2 - p.1)) (.single (.inl rfl)) (.inr (add_sub_cancel p.1 (q.1 + q.2)))

/-- The components of AES. -/
def design : Cipher GF256 4 4 := ⟨fun _ _ => sboxPerm, fun _ => mixColumn, shift⟩

end AESIndependence.AES
