import SymmetricActions.Classes.Generic
import Shared.LinearAlgebra.Binomial

/-! # One point disturbs few points of a free set (Lemmas 13.7 and 14.1)

Naming one more point may make some points of a free set lose their genericity. The set looks the same in every order, so
each subset of that size is lost to some point. There are few points, so the loss is small. This count takes the place of
the theorem on subgroups of small index in the alternating group (Lemma 7.4(c)). -/

noncomputable section
namespace SymmetricActions.LocalSymmetries
open Equiv Finset

variable {Ω : Type} [DecidableEq Ω] {k t : ℕ} {L : LocalSymmetries Ω k} {C F G S T Y Z : Finset Ω} {σ : Perm Ω} {p y : Ω}

theorem image_of_fixes_outside (fix : ∀ a ∉ Y, σ a = a) : Y.image σ = Y :=
  (map_eq_image σ.toEmbedding Y).symm.trans (map_perm fun a => not_imp_comm.1 (fix a))

/-- The permutations of `Y` are transitive on its subsets of a given size. -/
theorem exists_perm_image (hS : S ⊆ Y) (hT : T ⊆ Y) (eq : #T = #S) :
    ∃ σ : Perm Ω, (∀ a ∉ Y, σ a = a) ∧ S.image σ = T := by
  obtain ⟨σ, onto⟩ := Perm.exists_map_finset_eq (S.subtype (· ∈ Y)) (T.subtype (· ∈ Y))
    (by rw [card_subtype, card_subtype, filter_true_of_mem hS, filter_true_of_mem hT, eq])
  refine ⟨.ofSubtype σ, fun _ => σ.ofSubtype_apply_of_not_mem, ?_⟩
  rw [← subtype_map_of_mem hS, ← subtype_map_of_mem hT, ← onto]
  simp only [map_eq_image, image_image]
  exact image_congr fun a _ => σ.ofSubtype_apply_coe a

variable [Fintype Ω]

open Classical in
/-- The points that keep `Y` from being free over `F`. -/
def loss (L : LocalSymmetries Ω k) (F Y : Finset Ω) : Finset Ω := {y ∈ Y | ¬L.Generic (F ∪ Y.erase y) y}

theorem mem_loss : y ∈ L.loss F Y ↔ y ∈ Y ∧ ¬L.Generic (F ∪ Y.erase y) y := by simp [loss]

theorem loss_subset : L.loss F Y ⊆ Y := fun _ h => (mem_loss.1 h).1

theorem loss_eq_empty : L.loss F Y = ∅ ↔ L.Free F Y := by simp [Finset.ext_iff, mem_loss, Free]

theorem Holds.loss_image (h : L.Holds G σ) (sub : F ∪ Y ⊆ G) : L.loss (F.image σ) (Y.image σ) = (L.loss F Y).image σ := by
  ext y
  obtain ⟨y, rfl⟩ := σ.surjective y
  simp only [mem_loss, σ.injective.mem_finset_image]
  refine and_congr_right fun hy => ?_
  rw [← image_erase σ.injective, ← image_union, h.generic_iff (Subset.trans (fun c => by simp; grind) sub)]

theorem Holds.free_iff (h : L.Holds G σ) (sub : F ∪ Y ⊆ G) : L.Free (F.image σ) (Y.image σ) ↔ L.Free F Y := by
  rw [← loss_eq_empty, ← loss_eq_empty, h.loss_image sub, image_eq_empty]

theorem Free.union (h : L.Free F Y) (h' : L.Free (F ∪ Y) Z) (hC : L.Resists C t) (hY : Y ⊆ C) (hZ : Z ⊆ C) :
    L.Free F (Y ∪ Z) := by
  induction Z using Finset.induction_on with
  | empty => simpa using h
  | insert z Z new ih =>
    obtain ⟨hz, hZ⟩ := insert_subset_iff.1 hZ
    rw [union_insert]
    exact (ih (h'.mono (Subset.refl _) (subset_insert _ _)) hZ).insert
      (by simpa only [erase_insert new, union_assoc] using h' z (mem_insert_self _ _))
      fun y hy => hC.mem_classOf (union_subset hY hZ hy) hz

namespace Resists
variable (hC : L.Resists C t) (hY : Y ⊆ C)
include hC hY

/-- Every permutation of a free set is a local symmetry. -/
theorem holds_of_free (free : L.Free F Y) (small : #F ≤ k) (fix : ∀ a ∉ Y, σ a = a) : L.Holds (F ∪ Y) σ :=
  have onto := image_of_fixes_outside fix
  free.holds (onto.symm ▸ free) (fun a ha => fix a fun h => hC.notMem (hY h) (free.generic h) ha)
    (fun _ hy => hC.mem_classOf (hY hy) (hY (onto ▸ mem_image_of_mem σ hy))) small

/-- If one point causes a loss, then any other subset of the same size is the loss of some other point. -/
theorem exists_loss_eq (free : L.Free F Y) (small : #F + #Y < t) (hT : T ⊆ Y) (eq : #T = #(L.loss (insert p F) Y)) :
    ∃ σ : Perm Ω, L.Holds (insert p F ∪ Y) σ ∧ Y.image σ = Y ∧ L.loss (insert (σ p) F) Y = T := by
  obtain ⟨σ, fix, image⟩ := exists_perm_image loss_subset hT eq
  have fixF (a : Ω) (ha : a ∈ F) : σ a = a := fix a fun h => hC.notMem (hY h) (free.generic h) ha
  have := hC.le
  have := card_union_le F Y
  obtain ⟨τ, hτ, same⟩ := (hC.holds_of_free hY free (by omega) fix).extendTo (subset_insert p _)
    ((card_insert_le _ _).trans (by omega))
  rw [← insert_union] at hτ
  have onto : Y.image τ = Y := (image_congr fun a ha => same a (mem_union_right _ ha)).trans (image_of_fixes_outside fix)
  have lost := hτ.loss_image (Subset.refl _)
  rw [image_insert, onto, image_of_fixes fun a ha => (same a (mem_union_left _ ha)).trans (fixF a ha)] at lost
  exact ⟨τ, hτ, onto, lost.trans ((image_congr fun a ha => same a (mem_union_right _ (loss_subset ha))).trans image)⟩

/-- **The count.** Enlarge `Y` by `m` points that are generic over everything. The loss stays the same, and every subset of
its size needs a point of its own. -/
theorem choose_loss_le (free : L.Free F Y) (p : Ω) (m : ℕ) (small : #F + #Y + m < t) :
    (#Y + m).choose #(L.loss (insert p F) Y) ≤ Fintype.card Ω := by
  obtain ⟨Z, hZ, rfl, more⟩ := hC.exists_free (insert p F ∪ Y) m <| by
    have := card_union_le (insert p F) Y
    have := card_insert_le p F
    omega
  have apart : Disjoint Y Z := disjoint_right.2 fun z hz => hC.notMem (hZ hz) ((more.generic hz).mono subset_union_right)
  have same : L.loss (insert p F) (Y ∪ Z) = L.loss (insert p F) Y := by
    ext y
    simp only [mem_loss]
    refine ⟨fun ⟨hy, lost⟩ => ?_, fun ⟨hy, lost⟩ => ⟨mem_union_left _ hy, fun h => lost (h.mono fun c => by simp; grind)⟩⟩
    have hy : y ∈ Y := (mem_union.1 hy).resolve_right fun hz => lost ((more y hz).mono fun c => by simp; grind)
    refine ⟨hy, fun kept => lost ?_⟩
    have single : L.Free (insert p F ∪ Y.erase y) {y} := by simpa [Free] using kept
    exact (single.union (more.mono (fun c => by simp; grind) (Subset.refl _)) hC (singleton_subset_iff.2 (hY hy)) hZ y
      (by simp)).mono fun c => by simp; grind
  rw [← same, ← card_union_of_disjoint apart, ← card_powersetCard, ← card_univ]
  refine (card_le_card fun T hT => ?_).trans (card_image_le (f := fun q => L.loss (insert q F) (Y ∪ Z)))
  obtain ⟨σ, -, -, eq⟩ := hC.exists_loss_eq (union_subset hY hZ)
    (free.union (more.mono (fun c => by simp; grind) (Subset.refl _)) hC hY hZ)
    (by rw [card_union_of_disjoint apart]; omega) (mem_powersetCard.1 hT).1 (mem_powersetCard.1 hT).2
  exact mem_image.2 ⟨σ p, mem_univ _, eq⟩

/-- **One point causes only a logarithmic loss** (Lemma 13.7(a)). -/
theorem card_loss_lt (free : L.Free ∅ Y) (p : Ω) {m : ℕ} (few : Fintype.card Ω < 2 ^ m) (small : #Y + m < t) :
    #(L.loss {p} Y) < m := by
  have many {s : ℕ} (le : m ≤ s) : 2 ^ m ≤ (s + m).choose m := Nat.le_of_mul_le_mul_right
    (le_trans (by rw [← mul_pow]; gcongr; omega) (Nat.pow_le_choose_mul_pow (m.le_add_left s))) Nat.pow_self_pos
  by_contra! le
  refine few.not_ge ((many le).trans (le_trans ?_ (hC.choose_loss_le hY free p m (by simpa using small))))
  rw [← Nat.choose_symm_add]
  exact Nat.choose_le_choose _ (Nat.add_le_add_right (card_le_card loss_subset) m)

/-- **Naming a free set halves the class of a point that causes a partial loss** (Lemma 13.7(b)), because another type of
the same size causes another loss. -/
theorem not_generic_of_loss (free : L.Free ∅ Y) (small : #Y < t) (lost : y ∈ L.loss {p} Y) (lt : #(L.loss {p} Y) < #Y) :
    ¬L.Generic Y p := fun generic => by
  obtain ⟨T, hT, eq⟩ := exists_subset_card_eq (s := Y.erase y) (n := #(L.loss {p} Y))
    (by rw [card_erase_of_mem (loss_subset lost)]; omega)
  obtain ⟨σ, hσ, onto, other⟩ := hC.exists_loss_eq (p := p) hY free (by simpa using small) (hT.trans (erase_subset _ _)) eq
  have generic' := (hσ.generic_iff (by simp)).2 generic
  obtain ⟨ρ, hρ, fix, same⟩ := mem_typeOver.1 (generic.mem_typeOver (onto ▸ generic') (hσ.mem_classOf (by simp)))
  have := hρ.loss_image (F := {p}) (Y := Y) (by simp)
  rw [image_singleton, same, image_of_fixes fix, image_of_fixes fun a ha => fix a (loss_subset ha)] at this
  exact notMem_erase y Y (hT ((this.symm.trans other) ▸ lost))

end Resists
end SymmetricActions.LocalSymmetries
