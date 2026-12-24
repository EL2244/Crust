import OptimalRounds.Definitions

/-!
# Two copies of the cipher

A collision is an event about two copies of the cipher, with the same matrices and independent keys. So the objects that
act here are pairs of permutations. One affine layer of the two copies is a uniform element of the group `affinePairs`,
the paper's `Γ`, and the S-box layer is the same in both.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset Matrix

theorem zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-! ## The affine layers -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A permutation of the blocks for each of the two copies. The bits of a block are indexed by `ι`. -/
abbrev Pair (ι : Type) := Perm (ι → ZMod 2) × Perm (ι → ZMod 2)

/-- The map `x ↦ M x + u`. -/
def affineMap (M : GL ι (ZMod 2)) (u : ι → ZMod 2) : Perm (ι → ZMod 2) := Equiv.addRight u * MulAction.toPerm M

@[simp] theorem affineMap_apply (M : GL ι (ZMod 2)) (u x : ι → ZMod 2) : affineMap M u x = M.val *ᵥ x + u := rfl

theorem affineMap_one : affineMap (ι := ι) 1 0 = 1 := Equiv.ext fun x => by simp

theorem affineMap_mul (M M' : GL ι (ZMod 2)) (u u' : ι → ZMod 2) :
    affineMap M u * affineMap M' u' = affineMap (M * M') (affineMap M u u') :=
  Equiv.ext fun x => by simp [mulVec_add, add_assoc]

theorem affineMap_inv (M : GL ι (ZMod 2)) (u : ι → ZMod 2) :
    (affineMap M u)⁻¹ = affineMap M⁻¹ ((affineMap M u).symm 0) :=
  inv_eq_of_mul_eq_one_right (by rw [affineMap_mul, mul_inv_cancel, apply_symm_apply, affineMap_one])

variable (ι) in
/-- The group `Γ` of the pairs of affine maps that have the same matrix. -/
def affinePairs : Subgroup (Pair ι) where
  carrier := {η | ∃ M u u', η = (affineMap M u, affineMap M u')}
  one_mem' := ⟨1, 0, 0, by rw [affineMap_one]; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨M, u, u', rfl⟩ ⟨N, v, v', rfl⟩
    exact ⟨_, _, _, Prod.ext (affineMap_mul M N u v) (affineMap_mul M N u' v')⟩
  inv_mem' := by
    rintro _ ⟨M, u, u', rfl⟩
    exact ⟨_, _, _, Prod.ext (affineMap_inv M u) (affineMap_inv M u')⟩

variable (ι) in
/-- The group `G` of the pairs of even permutations. -/
abbrev evenPairs : Subgroup (Pair ι) := (alternatingGroup (ι → ZMod 2)).prod (alternatingGroup (ι → ZMod 2))

end

/-! ## The S-box layer -/

section
variable {g rest : ℕ}

/-- Apply `π k` to the three bits of box `k`, for every `k`. -/
def applyBoxes (π : Fin g → Perm (Word 3)) (x : Fin g × Fin 3 ⊕ Fin rest → ZMod 2) : Fin g × Fin 3 ⊕ Fin rest → ZMod 2
  | .inl (k, j) => π k (fun i => x (.inl (k, i))) j
  | .inr i => x (.inr i)

/-- The layer with the S-box `π k` in place `k`, as a permutation. -/
def boxLayer : (Fin g → Perm (Word 3)) →* Perm (Fin g × Fin 3 ⊕ Fin rest → ZMod 2) where
  toFun π :=
    { toFun := applyBoxes π
      invFun := applyBoxes π⁻¹
      left_inv x := by funext i; rcases i with ⟨k, j⟩ | i <;> simp [applyBoxes]
      right_inv x := by funext i; rcases i with ⟨k, j⟩ | i <;> simp [applyBoxes] }
  map_one' := by ext x i; rcases i with ⟨k, j⟩ | i <;> rfl
  map_mul' π π' := by ext x i; rcases i with ⟨k, j⟩ | i <;> rfl

@[simp] theorem boxLayer_inl (π : Fin g → Perm (Word 3)) (x : Fin g × Fin 3 ⊕ Fin rest → ZMod 2) (k : Fin g)
    (j : Fin 3) : boxLayer π x (.inl (k, j)) = π k (fun i => x (.inl (k, i))) j := rfl

@[simp] theorem boxLayer_inr (π : Fin g → Perm (Word 3)) (x : Fin g × Fin 3 ⊕ Fin rest → ZMod 2) (i : Fin rest) :
    boxLayer π x (.inr i) = x (.inr i) := rfl

end

variable (L : LowMC)

/-- The S-box layer `S`, as a permutation. -/
def sboxPerm : Perm L.Block := boxLayer fun _ => L.sbox

theorem coe_sboxPerm : ⇑L.sboxPerm = L.sboxLayer := by
  funext x i
  rcases i with ⟨k, j⟩ | i <;> rfl

/-! ## The sizes of the constants -/

/-- The masks `w` for which `x ↦ ⟨w, π x⟩` is affine. -/
def affineMasks (π : Word 3 → Word 3) : AddSubgroup (Word 3) where
  carrier := {w | ∃ (w' : Word 3) (e : ZMod 2), ∀ x, w ⬝ᵥ π x = w' ⬝ᵥ x + e}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨v, d, hv⟩ ⟨w, e, hw⟩ => ⟨v + w, d + e, fun x => by simp only [add_dotProduct, hv, hw]; ring⟩
  neg_mem' := fun ⟨w, e, hw⟩ => ⟨-w, -e, fun x => by simp only [neg_dotProduct, hw]; ring⟩

theorem mem_affineMasks {π : Word 3 → Word 3} {w : Word 3} :
    w ∈ affineMasks π ↔ ∃ (w' : Word 3) (e : ZMod 2), ∀ x, w ⬝ᵥ π x = w' ⬝ᵥ x + e := Iff.rfl

theorem card_affineMasks (π : Word 3 → Word 3) : Nat.card (affineMasks π) = affineComponents π + 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, affineComponents, ← card_insert_of_notMem (a := 0) (by simp)]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert, ← mem_affineMasks]
  by_cases hw : w = 0 <;> simp [hw]

/-- The affine components and zero form a proper subspace, so there are at most three of them. -/
theorem affineComponents_le : affineComponents L.sbox ≤ 3 := by
  have lagrange := (affineMasks L.sbox).card_addSubgroup_dvd_card
  have proper := L.nonaffine
  rw [card_affineMasks, show Nat.card (Word 3) = 8 by simp] at lagrange
  generalize affineComponents L.sbox = j at lagrange proper
  interval_cases j <;> omega

theorem le_β : 11 / 32 ≤ L.β := by
  unfold β
  gcongr
  exact le_add_of_nonneg_right (by positivity)

theorem β_le : L.β ≤ 5 / 8 := by
  have : (affineComponents L.sbox : ℝ) ≤ 3 := by exact_mod_cast L.affineComponents_le
  unfold β
  linarith

theorem β_pos : 0 < L.β := lt_of_lt_of_le (by norm_num) L.le_β

theorem τ_pos : 0 < L.τ := by
  have := L.β_pos
  unfold τ
  positivity

end OptimalRounds.LowMC
