import EKEM.Background.Parameters
import Shared.Algebra.QuadraticSpaces.Isometries

/-! # Words, masks and pads in terms of the bilinear form

`form` is the dot product on `Fin N → F`, `blockDot` on a block, and their sum on a word. -/

noncomputable section
namespace EKEM
open Module
export QuadraticSpace (form form_comm form_pi form_prod)

instance : NeZero (2 : F) := ⟨by decide⟩

instance (priority := high) : QuadraticSpace F Block where
  form := LinearMap.mk₂ F blockDot (by intros; simp [blockDot]; ring) (by intros; simp [blockDot]; ring)
    (by intros; simp [blockDot]; ring) (by intros; simp [blockDot]; ring)
  form_comm x y := by simp [blockDot, dotProduct_comm, add_comm]
  nondegenerate x h := Prod.ext (funext fun i => by simpa [blockDot] using h (0, Pi.single i 1))
    (funext fun i => by simpa [blockDot] using h (Pi.single i 1, 0))

theorem form_block (y y' : Block) : form y y' = blockDot y y' := rfl

theorem form_word (c c' : Word) :
    form c c' = positions c ⬝ᵥ positions c' + (blockDot (block₁ c) (block₁ c') + blockDot (block₂ c) (block₂ c')) := rfl

theorem finrank_block : finrank F Block = G := by simp

theorem finrank_word : finrank F Word = 2 * R := by simp [n, R]; omega

/-- The group of isometries of a quadratic space. -/
abbrev Isometries (V : Type) [AddCommGroup V] [Module F V] [QuadraticSpace F V] : Type := QuadraticSpace.Orthogonal F V

/-! ## Masks -/

namespace Mask
variable {N : ℕ} (g h : Mask N) (u v : Fin N → F) (i : Fin N)

/-- The product `g * h` applies `h` first. -/
instance : Group (Mask N) where
  one := default
  mul g h := ⟨h.perm.trans g.perm, fun i => h.negates i ^^ g.negates (h.perm i)⟩
  inv g := ⟨g.perm.symm, fun i => g.negates (g.perm.symm i)⟩
  mul_assoc _ _ _ := Mask.ext rfl (funext fun _ => (Bool.xor_assoc ..).symm)
  one_mul _ := Mask.ext rfl (funext fun _ => Bool.xor_false _)
  mul_one _ := Mask.ext rfl (funext fun _ => Bool.false_xor _)
  inv_mul_cancel g := Mask.ext g.perm.self_trans_symm (funext fun i =>
    show (g.negates i ^^ g.negates (g.perm.symm (g.perm i))) = false by simp)

@[simp] theorem one_perm : (1 : Mask N).perm i = i := rfl
@[simp] theorem one_negates : (1 : Mask N).negates i = false := rfl
@[simp] theorem mul_perm : (g * h).perm i = g.perm (h.perm i) := rfl
@[simp] theorem mul_negates : (g * h).negates i = (h.negates i ^^ g.negates (h.perm i)) := rfl
@[simp] theorem inv_perm : g⁻¹.perm = g.perm.symm := rfl
@[simp] theorem inv_negates : g⁻¹.negates i = g.negates (g.perm.symm i) := rfl

theorem apply_perm : g.apply v (g.perm i) = if g.negates i then -v i else v i := by simp [apply]

theorem apply_eq_iff {g : Mask N} {u v : Fin N → F} :
    g.apply u = v ↔ ∀ i, (if g.negates i then -u i else u i) = v (g.perm i) := by
  rw [funext_iff, g.perm.surjective.forall]
  simp only [apply_perm]

@[simp] theorem one_apply : (1 : Mask N).apply v = v := rfl

theorem mul_apply : (g * h).apply v = g.apply (h.apply v) := apply_eq_iff.2 fun i => by
  rw [mul_perm, apply_perm, apply_perm, mul_negates]
  cases h.negates i <;> cases g.negates (h.perm i) <;> simp

@[simp] theorem inv_apply_self : g⁻¹.apply (g.apply v) = v := by simp [← mul_apply]
@[simp] theorem apply_inv_self : g.apply (g⁻¹.apply v) = v := by simp [← mul_apply]

theorem apply_add : g.apply (u + v) = g.apply u + g.apply v :=
  apply_eq_iff.2 fun i => by simp only [Pi.add_apply, apply_perm]; split_ifs <;> ring

theorem apply_smul (c : F) : g.apply (c • v) = c • g.apply v :=
  apply_eq_iff.2 fun i => by simp [apply_perm]

@[simp] theorem apply_zero : g.apply 0 = 0 := apply_eq_iff.2 (by simp)

@[simp] theorem apply_dotProduct : g.apply u ⬝ᵥ g.apply v = u ⬝ᵥ v := by
  rw [dotProduct, ← Equiv.sum_comp g.perm]
  exact Finset.sum_congr rfl fun i _ => by simp only [apply_perm]; split_ifs <;> ring

/-- A mask is an isometry. -/
def isometry : Isometries (Fin N → F) :=
  .of { toFun := g.apply, map_add' := g.apply_add, map_smul' := fun c v => g.apply_smul v c } g.apply_dotProduct

@[simp] theorem coe_isometry : ⇑g.isometry = g.apply := rfl

theorem isLinear_applyFirst (ℓ : ℕ) : IsLinearMap F (g.applyFirst (ℓ := ℓ)) where
  map_add u v := funext <| Fin.addCases (fun i => by simp [applyFirst, apply]; split_ifs <;> ring)
    (by simp [applyFirst])
  map_smul c v := funext <| Fin.addCases (by simp [applyFirst, apply]) (by simp [applyFirst])

/-- So is a mask on the first coordinates. -/
def isometryFirst (ℓ : ℕ) : Isometries (Fin (N + ℓ) → F) := .of ((g.isLinear_applyFirst ℓ).mk' _) fun u v => by
  simpa [form_pi, dotProduct, Fin.sum_univ_add, applyFirst] using
    g.apply_dotProduct (u ∘ Fin.castAdd ℓ) (v ∘ Fin.castAdd ℓ)

@[simp] theorem coe_isometryFirst (ℓ : ℕ) : ⇑(g.isometryFirst ℓ) = g.applyFirst := rfl

end Mask

theorem image_applyFirst {N ℓ : ℕ} (g : Mask N) (Y : Code (N + ℓ)) : image g.applyFirst Y = g.isometryFirst ℓ • Y :=
  (image_eq_map (g.isometryFirst ℓ).linear Y).trans ((g.isometryFirst ℓ).smul_eq_map Y).symm

/-! ## Padded codes -/

/-- The isometry `(g, a₁, a₂)` of the words. -/
def wordIsometry (g : Mask n) (a₁ a₂ : Isometries Block) : Isometries Word := g.isometry.prod (a₁.prod a₂)

@[simp] theorem wordIsometry_apply (g : Mask n) (a₁ a₂ : Isometries Block) (c : Word) :
    wordIsometry g a₁ a₂ c = (g.apply c.1, a₁ c.2.1, a₂ c.2.2) := rfl

theorem wordIsometry_mul (g h : Mask n) (a₁ a₂ b₁ b₂ : Isometries Block) :
    wordIsometry g a₁ a₂ * wordIsometry h b₁ b₂ = wordIsometry (g * h) (a₁ * b₁) (a₂ * b₂) :=
  QuadraticSpace.Orthogonal.ext fun c => by simp [Mask.mul_apply]

theorem mem_move_isometries {g : Mask n} {a₁ a₂ : Isometries Block} {C : Padded} {c : Word × F} :
    c ∈ move g a₁ a₂ C ↔ ((wordIsometry g a₁ a₂)⁻¹ c.1, c.2) ∈ C := by
  have : move g a₁ a₂ C = C.map ((wordIsometry g a₁ a₂).linear.prodMap (.id : F →ₗ[F] F)) := by
    rw [← image_eq_map, move]
    exact congrArg (image · C) (funext fun c => by simp)
  rw [this]
  clear this
  generalize wordIsometry g a₁ a₂ = ψ
  exact ⟨by rintro ⟨d, hd, rfl⟩; simpa, fun h => ⟨_, h, by simp⟩⟩

theorem move_move (g h : Mask n) (a₁ a₂ b₁ b₂ : Isometries Block) (C : Padded) :
    move g a₁ a₂ (move h b₁ b₂ C) = move (g * h) ⇑(a₁ * b₁) ⇑(a₂ * b₂) C := Submodule.ext fun c => by
  simp only [mem_move_isometries, ← wordIsometry_mul, mul_inv_rev, QuadraticSpace.Orthogonal.mul_apply]

/-- The code `C` with the pad `c ↦ ⟨θ, c⟩`. -/
def withPad (C : Submodule F Word) (θ : Word) : Padded := C.map (LinearMap.id.prod (form θ))

@[simp] theorem mem_withPad {C : Submodule F Word} {θ : Word} {c : Word × F} :
    c ∈ withPad C θ ↔ c.1 ∈ C ∧ c.2 = form θ c.1 :=
  ⟨by rintro ⟨d, hd, rfl⟩; exact ⟨hd, rfl⟩, fun h => ⟨c.1, h.1, Prod.ext rfl h.2.symm⟩⟩

theorem move_withPad (g : Mask n) (a₁ a₂ : Isometries Block) (C : Submodule F Word) (θ : Word) :
    move g a₁ a₂ (withPad C θ) = withPad (wordIsometry g a₁ a₂ • C) (wordIsometry g a₁ a₂ θ) := by
  ext c
  simp only [mem_move_isometries, mem_withPad, QuadraticSpace.Orthogonal.mem_smul,
    (wordIsometry g a₁ a₂).form_apply_left]

end EKEM
