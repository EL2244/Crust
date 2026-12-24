import AESIndependence.Blocks.Block

/-!
# Groups that add a function of one block to another

A shear adds to one block, its target, a function of the rest of the state. The paper's transvection groups are the
shears whose function of a second block, the source, is affine (`x ← y`) or cubic (`x ⇐ y`).
-/

noncomputable section
namespace AESIndependence
open Equiv
open Subgroup (normalizer)

variable {V X Y Z K : Type} [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y] [Field K]

/-- The function `f` does not depend on the block `x`. -/
def Ignores (x : Block V X) (f : V → Z) : Prop := ∀ v a, f (v + x.incl a) = f v

/-- The permutation that adds `f v` to the block `x` of the state `v`. -/
def shear (x : Block V X) (f : V → X) (h : Ignores x f) : Perm V where
  toFun v := v + x.incl (f v)
  invFun v := v + x.incl (-f v)
  left_inv v := by simp only [h v]; simp
  right_inv v := by simp only [h v]; simp

@[simp] theorem shear_apply (x : Block V X) (f : V → X) (h : Ignores x f) (v : V) :
    shear x f h v = v + x.incl (f v) := rfl

/-- The group of the shears that add a function in `𝓕` to the block `x`. -/
def shears (x : Block V X) (𝓕 : AddSubgroup (V → X)) : Subgroup (Perm V) where
  carrier := {g | ∃ f ∈ 𝓕, Ignores x f ∧ ∀ v, g v = v + x.incl (f v)}
  one_mem' := ⟨0, 𝓕.zero_mem, fun _ _ => rfl, by simp⟩
  mul_mem' := fun ⟨f, hf, i, e⟩ ⟨f', hf', i', e'⟩ =>
    ⟨f' + f, 𝓕.add_mem hf' hf, fun v a => by simp [i v, i' v], fun v => by
      rw [Perm.mul_apply, e, e', i, add_assoc, Pi.add_apply, map_add]⟩
  inv_mem' := fun ⟨f, hf, i, e⟩ =>
    ⟨-f, 𝓕.neg_mem hf, fun v a => by simp [i v], fun v => by
      rw [Perm.inv_eq_iff_eq, e, i]; simp⟩

theorem shear_mem {x : Block V X} {𝓕 : AddSubgroup (V → X)} {f : V → X} (hf : f ∈ 𝓕) (h : Ignores x f) :
    shear x f h ∈ shears x 𝓕 := ⟨f, hf, h, fun _ => rfl⟩

theorem shears_mono (x : Block V X) {𝓕 𝓖 : AddSubgroup (V → X)} (h : 𝓕 ≤ 𝓖) : shears x 𝓕 ≤ shears x 𝓖 :=
  fun _ ⟨f, hf, rest⟩ => ⟨f, h hf, rest⟩

/-! ## The transvection groups -/

variable (X) in
/-- The linear functions of the bits of the block `y`. -/
def linearFunctions (y : Block V Y) : AddSubgroup (V → X) where
  carrier := {f | ∃ A : Y →+ X, ∀ v, f v = A (y.proj v)}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := fun ⟨A, h⟩ ⟨A', h'⟩ => ⟨A + A', fun v => by simp [h, h']⟩
  neg_mem' := fun ⟨A, h⟩ => ⟨-A, fun v => by simp [h]⟩

variable (X) in
/-- The affine functions of the bits of the block `y`. -/
def affineFunctions (y : Block V Y) : AddSubgroup (V → X) where
  carrier := {f | ∃ (A : Y →+ X) (d : X), ∀ v, f v = A (y.proj v) + d}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨A, d, h⟩ ⟨A', d', h'⟩ => ⟨A + A', d + d', fun v => by simp [h, h', add_add_add_comm]⟩
  neg_mem' := fun ⟨A, d, h⟩ => ⟨-A, -d, fun v => by simp [h, add_comm]⟩

variable (X) in
/-- For a block `y` that is a field, the affine functions of the bits of `y` and of its cube. -/
def cubicFunctions (y : Block V K) : AddSubgroup (V → X) where
  carrier := {f | ∃ (B A : K →+ X) (d : X), ∀ v, f v = B (y.proj v ^ 3) + A (y.proj v) + d}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := fun ⟨B, A, d, h⟩ ⟨B', A', d', h'⟩ =>
    ⟨B + B', A + A', d + d', fun v => by simp only [Pi.add_apply, AddMonoidHom.add_apply, h, h']; abel⟩
  neg_mem' := fun ⟨B, A, d, h⟩ => ⟨-B, -A, -d, fun v => by simp only [Pi.neg_apply, AddMonoidHom.neg_apply, h]; abel⟩

/-- The maps that add a linear function of `y` to `x`. -/
def linearShears (x : Block V X) (y : Block V Y) : Subgroup (Perm V) := shears x (linearFunctions X y)

/-- **Definition 8.6(a).** The affine transvection group `x ← y`. -/
def affineShears (x : Block V X) (y : Block V Y) : Subgroup (Perm V) := shears x (affineFunctions X y)

/-- **Definition 8.6(b).** The BCH transvection group `x ⇐ y`. -/
def cubicShears (x : Block V X) (y : Block V K) : Subgroup (Perm V) := shears x (cubicFunctions X y)

theorem linearShears_le_affineShears (x : Block V X) (y : Block V Y) : linearShears x y ≤ affineShears x y :=
  shears_mono x fun _ ⟨A, h⟩ => ⟨A, 0, by simp [h]⟩

theorem affineShears_le_cubicShears (x : Block V X) (y : Block V K) : affineShears x y ≤ cubicShears x y :=
  shears_mono x fun _ ⟨A, d, h⟩ => ⟨0, A, d, by simp [h]⟩

theorem Block.Disjoint.ignores {x : Block V X} {y : Block V Y} (h : x.Disjoint y) (f : Y → Z) :
    Ignores x fun v => f (y.proj v) := fun v a => by simp [h.right]

theorem Block.Disjoint.ignores_affine [AddCommGroup Z] {x : Block V X} {y : Block V Y} (h : x.Disjoint y) :
    ∀ f ∈ affineFunctions Z y, Ignores x f := fun _ ⟨_, _, e⟩ v a => by simp [e, h.right]

theorem Block.Disjoint.ignores_cubic [AddCommGroup Z] {x : Block V X} {y : Block V K} (h : x.Disjoint y) :
    ∀ f ∈ cubicFunctions Z y, Ignores x f := fun _ ⟨_, _, _, e⟩ v a => by simp [e, h.right]

/-! ## The linear and the affine group -/

variable (V) in
/-- The group `GL(V)` of the invertible linear maps of the bits. -/
def linearGroup : Subgroup (Perm V) where
  carrier := {g | ∀ u v, g (u + v) = g u + g v}
  one_mem' _ _ := rfl
  mul_mem' {g h} (hg : ∀ _ _, _) (hh : ∀ _ _, _) u v := by simp only [Perm.mul_apply, hg, hh]
  inv_mem' {g} hg := map_add (AddEquiv.mk g hg).symm

theorem mem_linearGroup {g : Perm V} : g ∈ linearGroup V ↔ ∀ u v, g (u + v) = g u + g v := Iff.rfl

theorem toEquiv_mem_linearGroup (L : V ≃+ V) : (L.toEquiv : Perm V) ∈ linearGroup V := map_add L

variable (V) in
/-- The group `AGL(V)` of the invertible affine maps of the bits. -/
def affineGroup : Subgroup (Perm V) := translations V ⊔ linearGroup V

theorem linearGroup_normalizes : linearGroup V ≤ normalizer (translations V) :=
  fun g hg => linear_normalizes ⟨g, hg⟩

theorem translations_le_affineGroup : translations V ≤ affineGroup V := le_sup_left

theorem linearGroup_le_affineGroup : linearGroup V ≤ affineGroup V := le_sup_right

theorem mem_affineGroup_of {g : Perm V} (h : ∀ u v, g (u + v) + g 0 = g u + g v) : g ∈ affineGroup V := by
  have linear : addKey (-g 0) * g ∈ linearGroup V := fun u v => by
    simp only [Perm.mul_apply, addKey_apply, eq_sub_of_add_eq (h u v)]; abel
  simpa [addKey_neg] using mul_mem (translations_le_affineGroup (addKey_mem (g 0))) (linearGroup_le_affineGroup linear)

theorem linearShears_le_linearGroup (x : Block V X) (y : Block V Y) : linearShears x y ≤ linearGroup V :=
  fun _ ⟨_, ⟨_, hf⟩, _, e⟩ u v => by simp only [e, hf, map_add]; abel

theorem affineShears_le_affineGroup (x : Block V X) (y : Block V Y) : affineShears x y ≤ affineGroup V :=
  fun _ ⟨_, ⟨_, _, hf⟩, _, e⟩ => mem_affineGroup_of fun u v => by simp only [e, hf, map_add, map_zero]; abel

end AESIndependence
