import AnyHardCode.Definitions

/-! # The group of masks

Inside the proofs a code is a subspace, and the masks form a group that acts on columns, points, words and codes. Lean's
actions are on the left, so the paper's `x g h` is `(h * g) • x`. -/

noncomputable section
namespace AnyHardCode

/-- A mask multiplies column `i` by `scale i` and moves it to `perm i`. -/
@[ext] structure Mask (F : Type) [Field F] (n : ℕ) : Type where
  perm : Equiv.Perm (Fin n)
  scale : Fin n → Fˣ

/-- The point `(i, c)` is `c` times the `i`-th unit vector. -/
abbrev Point (F : Type) [Field F] (n : ℕ) : Type := Fin n × Fˣ

/-- The codes of length `n`. -/
abbrev Code (F : Type) [Field F] (n : ℕ) : Type := Submodule F (Fin n → F)

namespace Mask
variable {F : Type} [Field F] {n : ℕ} (g h : Mask F n)

instance : Mul (Mask F n) := ⟨fun g h => ⟨g.perm * h.perm, fun i => g.scale (h.perm i) * h.scale i⟩⟩
instance : One (Mask F n) := ⟨⟨1, fun _ => 1⟩⟩
instance : Inv (Mask F n) := ⟨fun g => ⟨g.perm.symm, fun i => (g.scale (g.perm.symm i))⁻¹⟩⟩

@[simp] theorem mul_perm : (g * h).perm = g.perm * h.perm := rfl
@[simp] theorem mul_scale (i) : (g * h).scale i = g.scale (h.perm i) * h.scale i := rfl
@[simp] theorem one_perm : (1 : Mask F n).perm = 1 := rfl
@[simp] theorem one_scale (i) : (1 : Mask F n).scale i = 1 := rfl
@[simp] theorem inv_perm : g⁻¹.perm = g.perm.symm := rfl
@[simp] theorem inv_scale (i) : g⁻¹.scale i = (g.scale (g.perm.symm i))⁻¹ := rfl

instance : Group (Mask F n) where
  mul_assoc _ _ _ := Mask.ext (mul_assoc ..) (funext fun _ => mul_assoc ..)
  one_mul _ := Mask.ext (one_mul _) (funext fun _ => one_mul _)
  mul_one _ := Mask.ext (mul_one _) (funext fun _ => mul_one _)
  inv_mul_cancel g := Mask.ext (inv_mul_cancel g.perm) (funext fun _ => by simp)

/-- A mask is any permutation together with any scalars. -/
def equivProd : Mask F n ≃ Equiv.Perm (Fin n) × (Fin n → Fˣ) where
  toFun g := (g.perm, g.scale)
  invFun p := ⟨p.1, p.2⟩

instance [Finite F] : Finite (Mask F n) := .of_equiv _ equivProd.symm

/-! ## Actions -/

instance : MulAction (Mask F n) (Point F n) where
  smul g u := (g.perm u.1, g.scale u.1 * u.2)
  one_smul _ := Prod.ext rfl (one_mul _)
  mul_smul _ _ _ := Prod.ext rfl (mul_assoc ..)

@[simp] theorem smul_fst (u : Point F n) : (g • u).1 = g.perm u.1 := rfl
@[simp] theorem smul_snd (u : Point F n) : (g • u).2 = g.scale u.1 * u.2 := rfl

instance : FaithfulSMul (Mask F n) (Point F n) where
  eq_of_smul_eq_smul same :=
    Mask.ext (Equiv.ext fun i => congr($(same (i, 1)).1)) (funext fun i => by simpa using congr($(same (i, 1)).2))

/-- A mask as a linear map on words. -/
def onWords : (Fin n → F) →ₗ[F] Fin n → F where
  toFun v j := g.scale (g.perm.symm j) * v (g.perm.symm j)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

theorem onWords_apply (v : Fin n → F) (j) : g.onWords v j = g.scale (g.perm.symm j) * v (g.perm.symm j) := rfl

@[simp] theorem onWords_perm (v : Fin n → F) (i) : g.onWords v (g.perm i) = g.scale i * v i := by simp [onWords_apply]

@[simp] theorem onWords_one (v : Fin n → F) : (1 : Mask F n).onWords v = v := funext fun _ => one_mul _

theorem onWords_mul (v : Fin n → F) : (g * h).onWords v = g.onWords (h.onWords v) := by
  funext j
  obtain ⟨i, rfl⟩ := (g * h).perm.surjective j
  rw [onWords_perm]
  simp [mul_assoc]

instance : DistribMulAction (Mask F n) (Fin n → F) where
  smul g := g.onWords
  one_smul := onWords_one
  mul_smul := onWords_mul
  smul_zero g := g.onWords.map_zero
  smul_add g := g.onWords.map_add

instance : SMulCommClass (Mask F n) F (Fin n → F) := ⟨fun g => g.onWords.map_smul⟩

instance : MulAction (Mask F n) (Code F n) := Submodule.pointwiseDistribMulAction.toMulAction

theorem smul_eq_map (x : Code F n) : g • x = x.map g.onWords := rfl

theorem mem_smul {g : Mask F n} {x : Code F n} {v : Fin n → F} : v ∈ g • x ↔ g⁻¹.onWords v ∈ x :=
  Set.mem_smul_set_iff_inv_smul_mem (a := g)

@[simp] theorem onWords_mem_smul {g : Mask F n} {x : Code F n} {v : Fin n → F} : g.onWords v ∈ g • x ↔ v ∈ x :=
  Set.smul_mem_smul_set_iff (a := g)

/-! ## Masks with a given support -/

/-- The paper's `Mon(Z)`: the masks that fix every point outside the columns `Z`. -/
def on (Z : Finset (Fin n)) : Subgroup (Mask F n) := fixingSubgroup _ {u : Point F n | u.1 ∉ Z}

theorem mem_on {g : Mask F n} {Z : Finset (Fin n)} : g ∈ on Z ↔ ∀ u : Point F n, u.1 ∉ Z → g • u = u :=
  mem_fixingSubgroup_iff _

end Mask
end AnyHardCode
