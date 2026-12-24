import AESIndependence.Angles.Cosine
import AESIndependence.Blocks.Block
import AESIndependence.Word.Moebius

/-!
# The angle between opposite root groups

Adding a multiple of `y` to `x` and adding a multiple of `x` to `y` are the shifts of `SL₂` and their conjugates by the
flip. So their cosine is at most `1 / √q`, in whatever space the plane of `x` and `y` lies.
-/

noncomputable section
namespace AESIndependence
open Equiv Word

variable {F V : Type} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]

variable (F) in
/-- `SL₂`, acting on the plane. -/
def Word.plane : Moebius F (Perm (F × F)) where
  shift u := ⟨fun p => (p.1 + u * p.2, p.2), fun p => (p.1 - u * p.2, p.2), fun p => by simp, fun p => by simp⟩
  torus := MonoidHom.mk' (fun c => ⟨fun p => (c * p.1, (c : F)⁻¹ * p.2), fun p => ((c : F)⁻¹ * p.1, c * p.2),
    fun p => by simp, fun p => by simp⟩) fun c d => Equiv.ext fun p => by simp [mul_assoc, mul_left_comm]
  flip := Equiv.prodComm F F
  shift_add u v := Equiv.ext fun p => by simp; ring
  flip_mul_flip := rfl
  torus_mul_shift c u := Equiv.ext fun p => by have := c.ne_zero; simp; grind
  bruhat c := Equiv.ext fun p => by have := c.ne_zero; simp; grind

/-- **Lemma 10.1(a)**, for the root groups of the plane that `u` and `v` span. -/
theorem cos_opposite_roots [Fintype F] [Finite V] {u v : V} {φ ψ : V →ₗ[F] F} (φu : φ u ≠ 0) (φv : φ v = 0)
    (ψu : ψ u = 0) (ψv : ψ v ≠ 0) {X Y : Subgroup (Perm V)}
    (hX : ∀ g, g ∈ X ↔ ∃ c : F, ∀ x, g x = x + (c * ψ x) • u)
    (hY : ∀ g, g ∈ Y ↔ ∃ c : F, ∀ x, g x = x + (c * φ x) • v) :
    CosLE (X ⊔ Y) X Y (√(Fintype.card F : ℝ))⁻¹ := by
  let B : Block V (F × F) :=
    { incl := AddMonoidHom.mk' (fun p => (p.1 / φ u) • u + (p.2 / ψ v) • v) fun p p' => by
        simp only [Prod.fst_add, Prod.snd_add, add_div, add_smul]; abel
      proj := AddMonoidHom.mk' (fun x => (φ x, ψ x)) (by simp)
      proj_incl := by simp [φu, φv, ψu, ψv] }
  let m := (plane F).map B.act
  have upper (c : F) (x : V) : m.shift c x = x + (c / φ u * ψ x) • u := by
    simp [m, Moebius.map, Block.act_apply, B, plane, div_mul_eq_mul_div, -map_sub]
  have lower (c : F) (x : V) : (m.flip * m.shift c * m.flip) x = x + (c / ψ v * φ x) • v := by
    simp only [m, Moebius.map, ← map_mul, Block.act_apply]
    simp [B, plane, div_mul_eq_mul_div, -map_sub]
  obtain rfl : X = m.shifts := Subgroup.ext fun g => (hX g).trans
    ⟨fun ⟨c, hc⟩ => ⟨c * φ u, Equiv.ext fun x => by rw [upper, hc, mul_div_cancel_right₀ _ φu]⟩,
      fun ⟨c, hc⟩ => ⟨_, hc ▸ upper c⟩⟩
  have conj (c : F) (g : Perm V) : m.shift c = m.flip * g * m.flip⁻¹ ↔ m.flip * m.shift c * m.flip = g :=
    ⟨fun h => by simp [h, mul_assoc, m.flip_mul_flip], fun h => by simp [← h, mul_assoc, m.flip_mul_flip]⟩
  obtain rfl : Y = after m.flip m.shifts := Subgroup.ext fun g => (hY g).trans
    ⟨fun ⟨c, hc⟩ => ⟨c * ψ v, (conj _ g).2 (Equiv.ext fun x => by rw [lower, hc, mul_div_cancel_right₀ _ ψv])⟩,
      fun ⟨c, hc⟩ => ⟨_, (conj c g).1 hc ▸ lower c⟩⟩
  exact m.cosLE

end AESIndependence
