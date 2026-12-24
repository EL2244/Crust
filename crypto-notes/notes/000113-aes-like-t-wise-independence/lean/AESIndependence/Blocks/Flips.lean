import AESIndependence.Blocks.Binary
import AESIndependence.Blocks.Shears

/-!
# Flipping one bit

To see what a group `H` of permutations contains, we follow the maps that flip one bit according to a function of the
others. A single commutator rule produces all the maps of this kind that we need.
-/

noncomputable section
namespace AESIndependence
open Equiv Module

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {H H' : Subgroup (Perm V)} {u w : V} {f f' : V → ZMod 2}

/-- `H` contains the map that adds `u` to the states at which `f` is 1. -/
def Flips (H : Subgroup (Perm V)) (u : V) (f : V → ZMod 2) : Prop := ∃ g ∈ H, ∀ v, g v = v + f v • u

namespace Flips

theorem congr (h : Flips H u f) (e : ∀ v, f v = f' v) : Flips H u f' := funext e ▸ h

theorem mono (h : Flips H u f) (le : H ≤ H') : Flips H' u f := h.imp fun _ hg => ⟨le hg.1, hg.2⟩

theorem zero_left : Flips H 0 f := ⟨1, H.one_mem, by simp⟩

theorem zero : Flips H u fun _ => 0 := ⟨1, H.one_mem, by simp⟩

/-- Since the map is a permutation, `f` does not depend on the bit that is flipped. -/
theorem invariant (h : Flips H u f) (v : V) (c : ZMod 2) : f (v + c • u) = f v := by
  obtain ⟨g, -, hg⟩ := h
  rcases Binary.bit_cases c with rfl | rfl
  · simp
  rw [one_smul]
  by_contra ne
  have other : ∀ a b : ZMod 2, a ≠ b → 1 + a = b := by decide
  refine ne (congrArg f (g.injective ?_))
  rw [hg, hg, ← other _ _ ne, add_smul, one_smul, add_assoc]

theorem add (h : Flips H u f) (h' : Flips H u f') : Flips H u fun v => f v + f' v := by
  have invariant := h'.invariant
  obtain ⟨⟨g, hg, e⟩, g', hg', e'⟩ := h, h'
  exact ⟨g' * g, mul_mem hg' hg, fun v => by rw [Perm.mul_apply, e, e', invariant, add_smul, add_assoc]⟩

theorem sum {ι : Type} (s : Finset ι) {f : ι → V → ZMod 2} (h : ∀ i, Flips H u (f i)) :
    Flips H u fun v => ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s hi ih => exact ((h i).add ih).congr fun v => by rw [Finset.sum_insert hi]

/-- A linear map in `H` moves the bit. -/
theorem conj {g : Perm V} (hg : g ∈ H) (linear : g ∈ linearGroup V) (h : Flips H u fun v => f (g v)) :
    Flips H (g u) f := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨g * k * g⁻¹, mul_mem (mul_mem hg hk) (inv_mem hg), g.surjective.forall.2 fun v => ?_⟩
  have smul : ∀ (c : ZMod 2) v, g (c • v) = c • g v := ZMod.map_smul (AddMonoidHom.mk' g linear)
  simp [e, mem_linearGroup.1 linear, smul]

/-- **The commutator rule.** From flipping `u` by `f` and flipping `w` by `f'` we get flipping `u` by the product of
`f'` with the derivative of `f` along `w`. -/
theorem commutator (h : Flips H u f) (h' : Flips H w f') (ignores : ∀ v, f' (v + u) = f' v) :
    Flips H u fun v => f' v * (f (v + w) + f v) := by
  have along_w := h'.invariant
  have along_u (v : V) (c : ZMod 2) : f' (v + c • u) = f' v := by
    rcases Binary.bit_cases c with rfl | rfl <;> simp [ignores]
  have conjugate : Flips H u fun v => f (v + f' v • w) := by
    obtain ⟨⟨g, hg, e⟩, g', hg', e'⟩ := h, h'
    refine ⟨g' * g * g', mul_mem (mul_mem hg' hg) hg', fun v => ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, e' v, e, e', along_u, along_w, add_right_comm v, Binary.add_cancel]
  exact (conjugate.add h).congr fun v => by rcases Binary.bit_cases (f' v) with e | e <;> simp [e, ZModModule.add_self]

end Flips

/-! ## Transvections -/

theorem transvection_linear {g : Perm V} {φ : Dual (ZMod 2) V} (e : ∀ v, g v = v + φ v • u) : g ∈ linearGroup V :=
  fun v w => by simp only [e, map_add, add_smul]; abel

theorem flips_linearGroup {φ : Dual (ZMod 2) V} (h : φ u = 0) : Flips (linearGroup V) u φ :=
  have twice : Function.Involutive fun v => v + φ v • u := fun v => by simp [h, Binary.add_cancel]
  ⟨twice.toPerm _, transvection_linear fun _ => rfl, fun _ => rfl⟩

theorem flips_affineGroup {φ : Dual (ZMod 2) V} (h : φ u = 0) (c : ZMod 2) : Flips (affineGroup V) u fun v => φ v + c :=
  ((flips_linearGroup h).mono linearGroup_le_affineGroup).add
    ⟨addKey (c • u), translations_le_affineGroup (addKey_mem _), fun _ => rfl⟩

/-- The linear group is transitive on the states that are not zero. -/
theorem exists_linear_apply_eq {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) : ∃ g ∈ linearGroup V, g u = v := by
  obtain rfl | ne := eq_or_ne u v
  · exact ⟨1, one_mem _, rfl⟩
  obtain ⟨φ, φu, φv⟩ := Binary.exists_form hu ne
  obtain ⟨ψ, ψv, ψu⟩ := Binary.exists_form hv ne.symm
  obtain ⟨g, hg, e⟩ := flips_linearGroup (u := v - u) (φ := φ + ψ) (by simp [φu, φv, ψu, ψv, ZModModule.add_self])
  exact ⟨g, hg, by simp [e, φu, ψu]⟩

/-- The affine group is transitive on pairs of distinct states. -/
theorem exists_affine_apply_eq {a b a' b' : V} (h : a ≠ b) (h' : a' ≠ b') :
    ∃ g ∈ affineGroup V, g a = a' ∧ g b = b' := by
  obtain ⟨g, hg, e⟩ := exists_linear_apply_eq (sub_ne_zero.2 h) (sub_ne_zero.2 h')
  refine ⟨addKey (b' - g b) * g, mul_mem (translations_le_affineGroup (addKey_mem _)) (linearGroup_le_affineGroup hg),
    ?_, by simp⟩
  rw [Perm.mul_apply, addKey_apply, ← sub_add_cancel a b, mem_linearGroup.1 hg, e]
  abel

end AESIndependence
