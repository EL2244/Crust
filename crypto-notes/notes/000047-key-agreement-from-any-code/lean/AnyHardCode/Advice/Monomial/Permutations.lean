import AnyHardCode.Advice.Masks
import AnyHardCode.Codes.Time
import Shared.Complexity.PolyTime
import Shared.Cryptography.Spaces

/-! # Masks as permutations

The masks permute the multiples of the unit vectors, and the rows of a mask are the images of the unit vectors. So we can pass
between a mask and its permutation in polynomial time. Nothing else about the masks is used in the proof of Theorem 11.2. -/

noncomputable section
namespace AnyHardCode.Mon
open Complexity Cryptography Equiv Matrix

variable {F : Type} [Field F] {n : ℕ}

/-! ## Reading a mask -/

/-- A matrix as a mask, or the identity if it is none. -/
def ofMatrix : Mat F n → Mon F n := Function.extend toMatrix id 1

@[simp] theorem ofMatrix_toMatrix (g : Mon F n) : ofMatrix (toMatrix g) = g := toMatrix_injective.extend_apply ..

open Classical in
theorem toMatrix_ofMatrix (M : Mat F n) : toMatrix (ofMatrix M) = if IsMask M then M else 1 := by
  split_ifs with mask
  · obtain ⟨g, rfl⟩ := mask.exists_mon
    rw [ofMatrix_toMatrix]
  · exact congrArg toMatrix (Function.extend_apply' _ _ _ fun ⟨g, same⟩ => mask (same ▸ isMask g))

/-- Any bits as a mask. -/
def ofBits [Bits F] (v : Idx (Mon F n) → F2) : Mon F n := ofMatrix (.of fun i j => Function.invFun bits fun b => v ⟨i, j, b⟩)

@[simp] theorem ofBits_bits [Bits F] [Faithful F] (g : Mon F n) : ofBits (bits g) = g :=
  (congrArg ofMatrix (Matrix.ext fun _ _ => Function.leftInverse_invFun Faithful.inj _)).trans (ofMatrix_toMatrix g)

/-! ## The permutation of a mask -/

variable [Fintype F] [DecidableEq F]

variable (F n) in
/-- The multiples of the unit vectors. -/
def axes : Finset (Fin n → F) := Finset.univ.image fun p : Fin n × F => Pi.single p.1 p.2

theorem single_mem_axes (i : Fin n) (c : F) : Pi.single i c ∈ axes F n := Finset.mem_image_of_mem _ (Finset.mem_univ (i, c))

theorem vecMul_mem_axes (g : Mon F n) (v : axes F n) : v.1 ᵥ* toMatrix g ∈ axes F n := by
  obtain ⟨⟨i, c⟩, -, same⟩ := Finset.mem_image.1 v.2
  obtain ⟨σ, entries⟩ := isMask g
  convert single_mem_axes (σ i) (c * toMatrix g i (σ i))
  ext j
  by_cases at_image : j = σ i
  · simp [← same, at_image]
  · simp [← same, at_image, not_not.1 (mt (entries i j).1 at_image)]

/-- Matrices act on the right, so the inverse gives an action on the left. -/
instance : MulAction (Mon F n) (axes F n) where
  smul g v := ⟨_, vecMul_mem_axes g⁻¹ v⟩
  one_smul v := Subtype.ext (show v.1 ᵥ* _ = _ by simp)
  mul_smul g h v := Subtype.ext (show v.1 ᵥ* toMatrix (g * h)⁻¹ = v.1 ᵥ* toMatrix h⁻¹ ᵥ* toMatrix g⁻¹ by simp)

variable [Coded F]

variable (F n) in
/-- The number of these vectors. -/
def degree : ℕ := (allOf (axes F n)).length

variable (F n) in
/-- We number them in the order of their codes. -/
def numbering : Fin (degree F n) ≃ axes F n := nodup_allOf.getEquivOfForallMemList _ mem_allOf

/-- The permutation of a mask. -/
def toPerm : Mon F n →* Perm (Fin (degree F n)) := (numbering F n).symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom _ _)

/-- The mask of a permutation. -/
def ofPerm (σ : Perm (Fin (degree F n))) : Mon F n :=
  ofMatrix (.of fun i => (numbering F n (σ⁻¹ ((numbering F n).symm ⟨_, single_mem_axes i 1⟩))).1)

theorem toPerm_inv_apply (g : Mon F n) (k : Fin (degree F n)) :
    (toPerm g)⁻¹ k = (numbering F n).symm ⟨_, vecMul_mem_axes g (numbering F n k)⟩ := by
  rw [← map_inv]
  rfl

@[simp] theorem ofPerm_toPerm (g : Mon F n) : ofPerm (toPerm g) = g := by
  simp only [ofPerm, toPerm_inv_apply, apply_symm_apply, single_one_vecMul]
  exact ofMatrix_toMatrix g

/-! ## Polynomial time -/

/-- Machines too read a mask as its matrix. -/
instance : Coded (Mon F n) := ⟨fun g => enc (toMatrix g), enc_injective.comp toMatrix_injective⟩

instance [Bits F] [Coded (Idx F)] : Coded (Idx (Mon F n)) := inferInstanceAs (Coded (Idx (Mat F n)))

variable {α : Type} {e : α → Tree} {n : α → ℕ} {g : ∀ a, Mon F (n a)}

omit [DecidableEq F] in
@[local ptime] theorem pring_field : PRing e fun _ => F := .const F

@[ptime] theorem ptime_ofMatrix {M : ∀ a, Mat F (n a)} (hn : PTime e n) (hM : PTime e M) : PTime e fun a => ofMatrix (M a) := by
  suffices PTime e fun a => toMatrix (ofMatrix (M a)) from this
  simp only [toMatrix_ofMatrix]
  polytime

@[local ptime] theorem listed_axes (hn : PTime e n) : Listed e fun a => axes F (n a) := .coeFinset (by polytime)

@[ptime] theorem ptime_degree (hn : PTime e n) : PTime e fun a => degree F (n a) := (PTime.allOf (listed_axes hn)).length

@[ptime] theorem ptime_numbering (hn : PTime e n) : PTime e fun a => numbering F (n a) :=
  have vectors := listed_axes (F := F) hn
  show PTime e fun a k => (allOf (axes F (n a))).get k by polytime

@[ptime] theorem ptime_toPerm (hn : PTime e n) (hg : PTime e g) : PTime e fun a => toPerm (g a) := by
  have matrix : PTime e fun a => toMatrix (g a) := hg
  have inverse : PTime e fun a k => (toPerm (g a))⁻¹ k := by
    simp only [toPerm_inv_apply]
    polytime
  exact (PTime.permInv (show PTime e fun a => (toPerm (g a))⁻¹ from inverse)).congr fun _ => (inv_inv _).symm

@[ptime] theorem ptime_ofPerm {σ : ∀ a, Perm (Fin (degree F (n a)))} (hn : PTime e n) (hσ : PTime e σ) :
    PTime e fun a => ofPerm (σ a) := by
  polytime

variable [Bits F] [Coded (Idx F)]

@[ptime] theorem ptime_ofBits {v : ∀ a, Idx (Mon F (n a)) → F2} (hn : PTime e n) (hv : PTime e v) :
    PTime e fun a => ofBits (v a) := by
  have read (entry : (Idx F → F2) → F) (v : ∀ a, (Σ _ _ : Fin (n a), Idx F) → F2) (hv : PTime e v) :
      PTime e fun a => Matrix.of fun i j => entry fun b => v a ⟨i, j, b⟩ := by
    have table : PTime e fun _ => entry := .const entry
    polytime
  exact ptime_ofMatrix hn (read _ v hv)

@[ptime] theorem pspace [Faithful F] (hn : PTime e n) : PSpace e fun a => Mon F (n a) := by
  obtain ⟨places, read, write⟩ : PSpace e fun a => Mat F (n a) := pspace_matrix (.fin hn) (.fin hn) (.const F)
  replace read := PTime.pull read (fun p : Σ a, Mon F (n a) × Idx (Mat F (n a)) => ⟨p.1, toMatrix p.2.1, p.2.2⟩) .self
  replace write := PTime.pull write (fun p : Σ a, Mon F (n a) => ⟨p.1, toMatrix p.2⟩) .self
  exact ⟨places, read, write⟩

attribute [irreducible] ofMatrix ofBits degree toPerm ofPerm

end AnyHardCode.Mon
