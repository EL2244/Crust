import Shared.Quantum.Permutation.Products

/-! # The embedding of one random value

A random function is a family of independent random values. The database of one value has at most one entry, and the
embedding writes that entry and compresses it. -/

noncomputable section
namespace Shared.Quantum.IdealOracle
open Matrix Finset
variable (Y : Type)

/-- An oracle with a single query point. -/
def value : IdealOracle Y Unit Y Y where
  answer y _ := y
  entry _ y := y
  Has := Eq
  has_entry _ _ _ := Iff.rfl
  entry_injective _ _ _ h := h

namespace Value
variable {Y} {I : Finset Y}

theorem isDatabase_singleton (y : Y) : (value Y).IsDatabase {y} := ⟨y, fun _ h => (mem_singleton.1 h).symm⟩

theorem card_le (h : (value Y).IsDatabase I) : #I ≤ 1 :=
  h.elim fun _ h => card_le_one.2 fun a ha b hb => Eq.trans (Eq.symm (h a ha)) (h b hb)

variable [DecidableEq Y]

def write : Matrix (Finset Y) Y ℂ := basisMap fun y => {y}

theorem eq_of_write {y : Y} (h : write I y ≠ 0) : I = {y} := by_contra fun e => h (ite_eq_right e)

variable [Fintype Y]

def embed : Matrix (Finset Y) Y ℂ := (value Y).compress () * write (Y := Y)

theorem isDatabase_of_write {ψ : Ket Y} (h : (write *ᵥ ψ) I ≠ 0) : (value Y).IsDatabase I :=
  (exists_ne_zero_of_mulVec_ne_zero h).elim fun y h => eq_of_write h.1 ▸ isDatabase_singleton y

theorem isDatabase_of_embed {ψ : Ket Y} (h : (embed *ᵥ ψ) I ≠ 0) : (value Y).IsDatabase I := by_contra fun hI =>
  hI (isDatabase_of_write (ψ := ψ) (by rwa [embed, ← mulVec_mulVec, compress_mulVec_of_not_isDatabase _ hI] at h))

theorem isIsometry_write : IsIsometry (write (Y := Y)) := isIsometry_basisMap singleton_injective

theorem isIsometry_embed : IsIsometry (embed (Y := Y)) := ((value Y).isUnitary_compress ()).mul isIsometry_write

theorem embed_uniformKet [Nonempty Y] : embed *ᵥ uniformKet Y = ket ∅ := by
  have hz : ¬(value Y).Defined () ∅ := by simp [Defined]
  have all : (value Y).answers () ∅ = univ := eq_univ_of_forall fun y => mem_answers_iff_exists.2 ⟨y, rfl, contains_empty⟩
  have : write *ᵥ uniformKet Y = uniformOver (extensions ((value Y).forget ()) ∅) := by
    ext I
    rw [uniformOver_extensions, extensionAmp_forget hz, extensions_forget hz, all, card_univ]
    split_ifs with h
    · obtain ⟨y, -, rfl⟩ := mem_image.1 h
      exact basisMap_mulVec_image singleton_injective _ y
    · exact by_contra fun ne => (exists_ne_zero_of_mulVec_ne_zero ne).elim fun y hy =>
        h (mem_image.2 ⟨y, mem_univ y, (eq_of_write hy.1).symm⟩)
  rw [embed, ← mulVec_mulVec, this]
  exact compressAlong_uniformOver (forget_forget _ _) (extensions_forget_nonempty.2 ⟨isDatabase_empty, hz⟩)

end Value

open Value
variable [Fintype Y] [DecidableEq Y] [Nonempty Y]

def valueEmbedding : (value Y).Embedding where
  W := embed
  Wz _ := write
  isIsometry := isIsometry_embed
  isIsometry_at _ := isIsometry_write
  isDatabase _ y h := isDatabase_of_embed (ψ := ket y) (by rwa [mulVec_ket])
  isDatabase_at _ _ y h := eq_of_write h ▸ isDatabase_singleton y
  uniform := embed_uniformKet
  size t ψ hψ I h := by
    obtain _ | t := t
    · obtain ⟨c, rfl⟩ := eq_const_of_mem_degreeLE_zero hψ
      have : (fun _ => c) = (c * (√(Fintype.card Y : ℝ) : ℝ)) • uniformKet Y := by ext; simp [uniformKet]
      rw [this, mulVec_smul, embed_uniformKet] at h
      rw [show I = ∅ from by_contra fun e => h (by simp [ket_of_ne e]), card_empty]
    · exact (card_le (isDatabase_of_embed h)).trans (by omega)
  size_at _ _ _ _ _ h := (card_le (isDatabase_of_write h)).trans (by omega)
  degree I := by
    obtain rfl | h := I.eq_empty_or_nonempty
    · rw [← embed_uniformKet, mulVec_mulVec, isIsometry_embed.conjTranspose_mul, one_mulVec]
      exact uniformKet_mem_degreeLE _
    · exact degreeLE_mono (card_pos.2 h) (answer_mem_degreeLE (O := value Y) (embedᴴ *ᵥ ket I) ())
  valid z ψ := by
    rw [embed, ← mulVec_mulVec]
    exact validAlong_compressAlong (forget_forget _ _) fun J hJ => by_contra fun ne =>
      (exists_ne_zero_of_mulVec_ne_zero ne).elim fun y h =>
        (extensions_forget_nonempty.1 hJ).2 ⟨y, eq_of_write h.1 ▸ mem_singleton_self y⟩
  read _ _ y h := eq_of_write h ▸ mem_singleton_self y

theorem valueEmbedding_close (t : ℕ) : (valueEmbedding Y).Close t 0 := fun _ ψ _ => by
  show ‖(value Y).compress () *ᵥ embed *ᵥ ψ - write *ᵥ ψ‖₂ ≤ _
  rw [embed, ← mulVec_mulVec, compress_compress, sub_self, norm₂_zero, zero_mul]

end Shared.Quantum.IdealOracle
