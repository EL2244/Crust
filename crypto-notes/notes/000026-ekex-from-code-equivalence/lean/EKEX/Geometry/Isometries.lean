import EKEX.Geometry.Uniform
import EKEX.Geometry.Spaces

/-! # The group of isometries, and a uniform isometry that fixes a subspace -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode

/-- A linear map that keeps the dot product. -/
def Isom (p : ℕ) [Modulus p] (I : Type) [Fintype I] : Type :=
  letI dot : LinearMap.BilinForm (ZMod p) (I → ZMod p) := dotProductBilin (ZMod p) (ZMod p)
  dot.Isometry dot

variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {h : ℕ} {W W' X Y : Code p I} {x y : I → ZMod p} {g k : Isom p I}

namespace Isom

def of (L : (I → ZMod p) →ₗ[ZMod p] I → ZMod p) (dot : ∀ x y, L x ⬝ᵥ L y = x ⬝ᵥ y) : Isom p I := ⟨L, dot⟩
def map (g : Isom p I) : (I → ZMod p) →ₗ[ZMod p] I → ZMod p := g.toLinearMap

theorem dot (g : Isom p I) (x y : I → ZMod p) : g.map x ⬝ᵥ g.map y = x ⬝ᵥ y := g.map_app x y

instance : SMul (Isom p I) (I → ZMod p) := ⟨fun g x => g.map x⟩

@[ext] theorem ext (e : ∀ x : I → ZMod p, g • x = k • x) : g = k := LinearMap.BilinForm.Isometry.ext e

instance : Finite (Isom p I) := .of_injective (fun g (x : I → ZMod p) => g • x) fun _ _ e => ext (congrFun e)

theorem bijective (g : Isom p I) : Function.Bijective g.map := Finite.injective_iff_bijective.1 fun x y e =>
  dotProduct_eq _ _ fun u => by rw [← g.dot, e, g.dot]

instance : Group (Isom p I) where
  mul := LinearMap.BilinForm.Isometry.comp
  one := LinearMap.BilinForm.Isometry.id _
  inv g :=
    let e := LinearEquiv.ofBijective g.map g.bijective
    of e.symm fun x y => (g.dot _ _).symm.trans (congrArg₂ _ (e.apply_symm_apply x) (e.apply_symm_apply y))
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel g := ext (LinearEquiv.ofBijective g.map g.bijective).symm_apply_apply

instance : Inhabited (Isom p I) := ⟨1⟩

instance : DistribMulAction (Isom p I) (I → ZMod p) where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero g := g.map.map_zero
  smul_add g := g.map.map_add

instance : SMulCommClass (Isom p I) (ZMod p) (I → ZMod p) := ⟨fun g => g.map.map_smul⟩

instance : MulAction (Isom p I) (Code p I) := Submodule.pointwiseDistribMulAction.toMulAction

/-- A permutation of the coordinates. -/
def ofPerm (π : Equiv.Perm I) : Isom p I := of (LinearMap.funLeft _ _ π) fun x y => comp_equiv_dotProduct_comp_equiv x y π

theorem ofPerm_smul (π : Equiv.Perm I) (x : I → ZMod p) : (ofPerm π : Isom p I) • x = x ∘ π := rfl
theorem ofPerm_smul_code (π : Equiv.Perm I) (X : Code p I) : (ofPerm π : Isom p I) • X = X.restrict π := rfl

/-- A change of signs. -/
def ofSigns (s : I → Bool) : Isom p I :=
  of (LinearMap.mulLeft (ZMod p) fun i => sign (s i)) fun x y => sum_congr rfl fun i _ => by cases e : s i <;> simp [sign, e]

/-- The reflection in `w`. It is the identity if `w` is isotropic. -/
def reflection (w : I → ZMod p) : Isom p I :=
  of (Module.preReflection w ((2 / (w ⬝ᵥ w)) • (dotProductBilin (ZMod p) (ZMod p)).flip w)) fun u v => by
    show (u - (2 / (w ⬝ᵥ w) * (u ⬝ᵥ w)) • w) ⬝ᵥ (v - (2 / (w ⬝ᵥ w) * (v ⬝ᵥ w)) • w) = _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm w v]
    by_cases e : w ⬝ᵥ w = 0
    · simp [e]
    · linear_combination 2 / (w ⬝ᵥ w) * (u ⬝ᵥ w) * (v ⬝ᵥ w) * div_mul_cancel₀ 2 e

theorem reflection_smul (w v : I → ZMod p) : reflection w • v = v - (2 / (w ⬝ᵥ w) * (v ⬝ᵥ w)) • w := rfl

end Isom

theorem smul_scalar (g : Isom p I) (c : ZMod p) (x : I → ZMod p) : g • c • x = c • g • x := smul_comm g c x
@[simp] theorem dot_smul (g : Isom p I) (x y : I → ZMod p) : (g • x) ⬝ᵥ (g • y) = x ⬝ᵥ y := g.dot x y
theorem dot_inv (g : Isom p I) (x y : I → ZMod p) : x ⬝ᵥ (g⁻¹ • y) = (g • x) ⬝ᵥ y := by rw [← dot_smul g, smul_inv_smul]

theorem mem_smul : x ∈ g • X ↔ g⁻¹ • x ∈ X := Set.mem_smul_set_iff_inv_smul_mem (a := g) (A := (X : Set (I → ZMod p)))

@[simp] theorem smul_mem_smul : g • x ∈ g • X ↔ x ∈ X := by rw [mem_smul, inv_smul_smul]

@[simp] theorem smul_le_smul_code : g • X ≤ g • Y ↔ X ≤ Y :=
  ⟨fun a _ b => smul_mem_smul.1 (a (smul_mem_smul.2 b)), fun a _ b => mem_smul.2 (a (mem_smul.1 b))⟩

@[simp] theorem dim_smul (g : Isom p I) (X : Code p I) : dim (g • X) = X.dim :=
  Submodule.finrank_map_of_injective g.bijective.1 X

theorem smul_inf (g : Isom p I) (X Y : Code p I) : g • (X ⊓ Y) = g • X ⊓ g • Y := by
  ext x; simp only [mem_smul, Submodule.mem_inf]

theorem smul_sup (g : Isom p I) (X Y : Code p I) : g • (X ⊔ Y) = g • X ⊔ g • Y := Submodule.smul_sup' g X Y

theorem smul_line (g : Isom p I) (x : I → ZMod p) : g • line x = line (g • x) :=
  (Submodule.map_span g.map {x}).trans (congrArg _ Set.image_singleton)

theorem smul_dual (g : Isom p I) (X : Code p I) : g • X.dual = dual (g • X) := by
  ext x; simp only [mem_smul, mem_dual, dot_inv]
  exact ⟨fun a y b => by simpa using a _ b, fun a y b => a _ (by simpa using b)⟩

@[simp] theorem orth_smul : g • X ≤ dual (g • X) ↔ X ≤ X.dual := by rw [← smul_dual, smul_le_smul_code]

@[simp] theorem selfOrthogonal_smul : SelfOrthogonal h (g • X) ↔ SelfOrthogonal h X := by
  rw [SelfOrthogonal, orth_smul, dim_smul]; rfl

/-! ## Isometries that fix a subspace -/

/-- `g` fixes every vector of `W`. -/
def Fixes (W : Code p I) (g : Isom p I) : Prop := ∀ x ∈ W, g • x = x

theorem fixes_one : Fixes W (1 : Isom p I) := fun _ _ => rfl
theorem fixes_bot (g : Isom p I) : Fixes ⊥ g := fun x m => by rw [(Submodule.mem_bot _).1 m, smul_zero]

theorem fixes_reflection (m : x ∈ W.dual) : Fixes W (.reflection x) := fun v k => by
  rw [Isom.reflection_smul, m v k, mul_zero, zero_smul, sub_zero]

theorem fixes_ofPerm {B : Finset I} {π : Equiv.Perm I} (e : ∀ i ∈ B, π i = i) : Fixes (space p B) (.ofPerm π) :=
  fun x m => funext fun i => show x (π i) = x i by
    by_cases a : i ∈ B
    · rw [e i a]
    · rw [mem_space.1 m i a, mem_space.1 m (π i) fun b => a (by rwa [π.injective (e _ b)] at b)]

namespace Fixes

theorem mul (a : Fixes W g) (b : Fixes W k) : Fixes W (g * k) := fun x m => by rw [mul_smul, b x m, a x m]
theorem inv (a : Fixes W g) : Fixes W g⁻¹ := fun x m => inv_smul_eq_iff.2 (a x m).symm
theorem mono (a : Fixes W g) (le : W' ≤ W) : Fixes W' g := fun x m => a x (le m)

theorem sup (a : Fixes W g) (b : Fixes W' g) : Fixes (W ⊔ W') g := fun x m => by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 m
  rw [smul_add, a y hy, b z hz]

theorem sup_line (a : Fixes W g) (e : g • x = x) : Fixes (W ⊔ line x) g := a.sup fun y m => by
  obtain ⟨c, rfl⟩ := mem_line.1 m
  rw [smul_scalar, e]

theorem conj (a : Fixes W k) (g : Isom p I) : Fixes (g • W) (g * k * g⁻¹) := fun x m => by
  rw [mul_smul, mul_smul, a _ (mem_smul.1 m), smul_inv_smul]

theorem sub_mem (a : Fixes W g) (x : I → ZMod p) : g • x - x ∈ W.dual := fun w m => by
  rw [dotProduct_sub, ← dot_smul g w x, a w m, sub_self]

theorem smul_of_le (a : Fixes W g) (le : X ≤ W) : g • X = X :=
  (eq_of_dim_le (fun x m => a x (le m) ▸ smul_mem_smul.2 m) (dim_smul g X).le).symm

theorem smul_of_dual_le (a : Fixes W g) (le : W.dual ≤ X) : g • X = X := by
  rw [← dual_dual X, smul_dual, a.smul_of_le ((dual_le_dual le).trans (dual_dual W).le)]

theorem smul_mem_iff (a : Fixes W g) : g • x ∈ W ↔ x ∈ W := by
  rw [← smul_mem_smul (g := g) (x := x), a.smul_of_le le_rfl]

end Fixes

/-- A uniform isometry among those that fix every vector of `W`. -/
def fixing (W : Code p I) : Law (Isom p I) := uniformOn (Fixes W)

variable (p) in
/-- A uniform isometry of the coordinates in `B`. -/
abbrev isometryOn (B : Finset I) : Law (Isom p I) := fixing (space p B).dual

theorem mem_support_fixing : g ∈ (fixing W).support ↔ Fixes W g := mem_support_uniformOn ⟨1, fixes_one⟩

theorem fixing_congr {φ ψ : Isom p I → ℝ} (e : ∀ g, Fixes W g → φ g = ψ g) : (fixing W).ex φ = (fixing W).ex ψ :=
  Law.ex_congr_support _ fun g m => e g (mem_support_fixing.1 m)

theorem fixing_left (a : Fixes W g) (φ : Isom p I → ℝ) : ((fixing W).ex fun k => φ (g * k)) = (fixing W).ex φ :=
  ex_uniformOn_equiv ⟨1, fixes_one⟩ (Equiv.mulLeft g) (fun k => ⟨fun b => by simpa using a.inv.mul b, a.mul⟩) φ

theorem fixing_right (a : Fixes W g) (φ : Isom p I → ℝ) : ((fixing W).ex fun k => φ (k * g)) = (fixing W).ex φ :=
  ex_uniformOn_equiv ⟨1, fixes_one⟩ (Equiv.mulRight g) (fun k => ⟨fun b => by simpa using b.mul a.inv, (·.mul a)⟩) φ

theorem fixing_inv (W : Code p I) (φ : Isom p I → ℝ) : ((fixing W).ex fun k => φ k⁻¹) = (fixing W).ex φ :=
  ex_uniformOn_equiv ⟨1, fixes_one⟩ (Equiv.inv _) (fun k => ⟨fun b => by simpa using b.inv, Fixes.inv⟩) φ

theorem fixing_conj (W : Code p I) (g : Isom p I) (φ : Isom p I → ℝ) :
    ((fixing W).ex fun k => φ (g * k * g⁻¹)) = (fixing (g • W)).ex φ :=
  ex_uniformOn_equiv ⟨1, fixes_one⟩ (MulAut.conj g).toEquiv
    (fun k => ⟨fun b => by simpa [mul_assoc] using b.conj g⁻¹, fun b => b.conj g⟩) φ

/-- A uniform isometry moves a point to a uniform point of its orbit. -/
theorem fixing_orbit {Ω : Type} [MulAction (Isom p I) Ω] [Finite Ω] [Inhabited Ω] {a : Ω} {P : Ω → Prop}
    (e : ∀ b, P b ↔ ∃ g, Fixes W g ∧ g • a = b) : ((fixing W).map fun g => g • a) = uniformOn P := by
  have key (b) (m : P b) : ((fixing W).map fun g => g • a).mass b = (fixing W).pr fun g => g • a = a := by
    obtain ⟨g, w, rfl⟩ := (e b).1 m
    rw [Law.mass_map, Law.pr, ← fixing_left w]
    exact Law.pr_congr _ fun k => by rw [mul_smul, smul_left_cancel_iff]
  refine eq_uniformOn (fun b m => ?_) fun b c m k => by rw [key b m, key c k]
  obtain ⟨g, w, rfl⟩ := Law.mem_support_map.1 m
  exact (e _).2 ⟨g, mem_support_fixing.1 w, rfl⟩

end EKEX.Geometry
