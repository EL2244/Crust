import EKEM.Background.Echelon
import EKEM.ChosenCiphertexts.Embedding.Definition

/-! # The map `straighten Λ` is an isometry that takes `Λ` to `{z = 0}` -/

noncomputable section
namespace EKEM
open Module QuadraticSpace

variable {Λ : Submodule F Block}

/-- The self-dual code `{z = 0}` of a block. -/
abbrev horizontal : Submodule F Block := LinearMap.ker (.snd F _ _ : Block →ₗ[F] Fin w → F)

theorem isLinear_freeCoordinates (Λ : Submodule F Block) : IsLinearMap F (freeCoordinates Λ) where
  map_add _ _ := funext fun _ => by simp only [freeCoordinates, Pi.add_apply]; split_ifs <;> rfl
  map_smul _ _ := funext fun _ => by simp only [freeCoordinates, Pi.smul_apply]; split_ifs <;> rfl

theorem eq_zero_of_freeCoordinates (h : Λ.SelfDual) {y : Block} (hy : y ∈ Λ) (zero : freeCoordinates Λ y = 0) :
    y = 0 := by
  have zero (j) : (if j ∈ pivots (Λ.map (.fst F _ _)) then y.1 j else y.2 j) = 0 := congrFun zero j
  have x : y.1 = 0 := eq_zero_of_pivots (C := Λ.map (.fst F _ _)) ⟨y, hy, rfl⟩ fun j hj =>
    (ite_eq_left hj).symm.trans (zero j)
  refine Prod.ext x (funext fun j => ?_)
  obtain ⟨_, ⟨b, hb, rfl⟩, unit⟩ := exists_of_pivots (Λ.map (.fst F _ _)) (Pi.single j 1)
  have : y.2 ⬝ᵥ b.1 = y.2 ⬝ᵥ Pi.single j 1 := Finset.sum_congr rfl fun i _ => by
    by_cases hi : i ∈ pivots (Λ.map (.fst F _ _))
    · exact congrArg _ (unit i hi)
    · rw [(ite_eq_right hi).symm.trans (zero i), zero_mul, zero_mul]
  simpa [form_block, blockDot, x, this] using h.form_eq_zero hy hb

theorem exists_freeCoordinates (h : Λ.SelfDual) (v : Fin w → F) : ∃ b ∈ Λ, freeCoordinates Λ b = v := by
  have dim := h.finrank_eq.trans finrank_block
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (isLinear_freeCoordinates Λ).mk' _ ∘ₗ Λ.subtype) (by rw [finrank_fin_fun]; unfold G at dim; omega)).1
    ((injective_iff_map_eq_zero _).2 fun y zero => Subtype.ext (eq_zero_of_freeCoordinates h y.2 zero)) v
  exact ⟨b, b.2, hb⟩

theorem exists_straighten (h : Λ.SelfDual) : ∃ a : Isometries Block, straighten Λ = a ∧ a • Λ = horizontal := by
  let X := (isLinear_freeCoordinates Λ).mk' _
  let b (i : Fin w) := Classical.epsilon fun b => b ∈ Λ ∧ freeCoordinates Λ b = Pi.single i 1
  have hb (i) : b i ∈ Λ ∧ X (b i) = Pi.single i 1 := Classical.epsilon_spec (exists_freeCoordinates h _)
  let Z : Block →ₗ[F] Fin w → F := .pi fun i => LinearMap.flip form (b i)
  -- The block is the direct sum of `Λ` and the kernel of `X`, and both are self-orthogonal.
  let lift (y : Block) := ∑ i, X y i • b i
  have mem (y) : lift y ∈ Λ := Λ.sum_mem fun i _ => Λ.smul_mem _ (hb i).1
  have rest (y) : X (y - lift y) = 0 := funext fun j => by simp [lift, (hb _).2, Finset.sum_apply, Pi.single_apply]
  have kernel {y y'} (hy : X y = 0) (hy' : X y' = 0) : form y y' = 0 := by
    rw [form_block, blockDot, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have zeros : freeCoordinates Λ y j = 0 ∧ freeCoordinates Λ y' j = 0 := ⟨congrFun hy j, congrFun hy' j⟩
    unfold freeCoordinates at zeros
    split_ifs at zeros <;> simp [zeros]
  have product (y y') : X y ⬝ᵥ Z y' = form y' (lift y) := by simp [lift, Z, dotProduct]
  refine ⟨.of (X.prod Z) fun y y' => ?_, rfl, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · have := kernel (rest y) (rest y')
    simp only [map_sub, LinearMap.sub_apply, h.form_eq_zero (mem y) (mem y'), form_comm (lift y) y'] at this
    change X y ⬝ᵥ Z y' + Z y ⬝ᵥ X y' = _
    rw [dotProduct_comm (Z y), product, product]
    linear_combination -this
  · rw [Orthogonal.smul_eq_map]
    rintro _ ⟨y, hy, rfl⟩
    exact funext fun i => h.form_eq_zero hy (hb i).1
  · rw [Orthogonal.finrank_smul]
    exact Nat.eq_of_mul_eq_mul_left two_pos (h.finrank_eq.trans selfDual_horizontal.finrank_eq.symm)

/-- `straighten Λ` as an isometry. -/
def straightener (Λ : Submodule F Block) : Isometries Block :=
  Classical.epsilon fun a : Isometries Block => straighten Λ = a ∧ a • Λ = horizontal

theorem straightener_spec (h : Λ.SelfDual) : straighten Λ = straightener Λ ∧ straightener Λ • Λ = horizontal :=
  Classical.epsilon_spec (exists_straighten h)

end EKEM
