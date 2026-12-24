import AESIndependence.Angles.Orbits
import AESIndependence.InversionColumn.Additions

/-!
# Tilting the direction of an addition

One group adds functions of a word in certain directions, and a second group tilts these directions by a random linear
map. A character is trivial in the directions of a subspace. The tilted directions lie in that subspace either always,
or with probability at most `1 / q`. This gives two of the three angles of Lemma 12.2(a).
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv Finset

variable {F C κ : Type} [Field F] [AddCommGroup C] [Module F C] {a : ℕ}

/-- An affine subspace that is not everything has at most a fraction `1 / q` of the points. -/
theorem pr_le_of_affine [Fintype F] [Finite C] {P : C → Prop}
    (affine : ∀ (z : F) i j k, P i → P j → P k → P (k + z • (i - j))) {out : C} (proper : ¬P out) :
    (unif C).pr P ≤ 1 / Fintype.card F := by
  classical
  by_cases! some : ∀ i, ¬P i
  · rw [Law.pr_eq_zero _ some]; positivity
  obtain ⟨k, hk⟩ := some
  have slide (z : F) : (unif C).pr P = (unif C).ex fun i => if P (i + z • (out - k)) then 1 else 0 := by
    rw [← Law.pr_eq, pr_unif_comp (law_add_right _)]
  rw [← (unif F).ex_const ((unif C).pr P), Law.ex_congr _ slide, Law.ex_comm]
  refine Law.ex_le_const _ fun i => ?_
  rw [ex_unif, sum_boole]
  refine div_le_div_of_nonneg_right (Nat.cast_le_one.2 (card_le_one.2 fun z hz w hw => ?_)) (Nat.cast_nonneg _)
  by_contra ne
  have h := affine (z - w)⁻¹ _ _ k (mem_filter.1 hz).2 (mem_filter.1 hw).2 hk
  rw [add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 ne), add_sub_cancel] at h
  exact proper h

variable (T : C →ₗ[F] (Fin a → F) →ₗ[F] Fin a → F) (nil : ∀ i j x, T i (T j x) = 0)

/-- The maps `1 + T i`, for a space of linear maps `T i` any two of which have product zero. -/
def tilts : Subgroup (Perm (Fin a → F)) where
  carrier := {g | ∃ i, ∀ x, g x = x + T i x}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := fun ⟨i, hi⟩ ⟨j, hj⟩ => ⟨j + i, fun x => by simp [hi, hj, nil, add_assoc]⟩
  inv_mem' := fun ⟨i, hi⟩ => ⟨-i, fun x => Perm.inv_eq_iff_eq.2 (by simp [hi, nil])⟩

/-- The map `1 + T i`. -/
def tilt (i : C) : Perm (Fin a → F) :=
  ⟨fun x => x + T i x, fun x => x - T i x, fun x => by simp [nil], fun x => by simp [nil]⟩

theorem tilt_apply (i : C) (x : Fin a → F) : tilt T nil i x = x + T i x := rfl

theorem tilt_mem (i : C) : tilt T nil i ∈ tilts T nil := ⟨i, fun _ => rfl⟩

theorem tilts_le_fieldLinearGroup : tilts T nil ≤ fieldLinearGroup F a := fun _ ⟨i, h⟩ =>
  mem_fieldLinearGroup.2 ⟨fun x y => by simp [h, add_add_add_comm], fun c x => by simp [h]⟩

theorem spreads_tilts [Fintype F] [CharP F 2] [Finite C] {s : Fin a} (keeps : ∀ i x, T i x s = 0) {K : Set (F → F)}
    (closed : ∀ c : F, ∀ h ∈ K, (fun z => c * h z) ∈ K) {u : κ → Fin a → F} (hu : ∀ k, u k s = 0)
    {X : Subgroup (Perm (Fin a → F))} (hX : ∀ g, g ∈ X ↔ ∃ h ∈ K, ∃ k, ∀ x, g x = x + h (x s) • u k) :
    Spreads X (tilts T nil) (1 / Fintype.card F) := by
  refine .of_characters (additions s) (unif C) (fun k : K × κ => additions s fun z => k.1.1 z • u k.2) (tilt T nil)
    (fun i k z => k.1.1 z • (u k.2 - T i (u k.2))) (fun g => (hX g).trans ⟨?_, ?_⟩)
    (fun g => exists_congr fun i => ⟨fun h => (Equiv.ext h).symm, fun h x => h ▸ rfl⟩)
    (fun i k => Equiv.ext fun x => ?_) fun χ ⟨out, k, ne⟩ => ?_
  · exact fun ⟨h, hh, k, eq⟩ => ⟨(⟨h, hh⟩, k), Equiv.ext fun x => (additions_smul (hu k) h x).trans (eq x).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, k.1.2, k.2, additions_smul (hu _) _⟩
  · rw [Perm.mul_apply, Perm.mul_apply, additions_smul (hu _), additions_smul (by simp [hu, keeps])]
    simp only [tilt_apply, Pi.add_apply, keeps, add_zero, map_add, map_smul, map_sub, nil, smul_zero, sub_zero,
      smul_sub]
    abel
  · refine le_trans (Law.pr_mono _ fun i all k h hh => all (⟨h, hh⟩, k))
      (pr_le_of_affine (P := fun i => ∀ k, u k - T i (u k) ∈ blindDirections χ K closed) (fun z i j l hi hj hl k => ?_)
        (out := out) fun all => ne (all k.2 _ k.1.2))
    convert add_mem (hl k) (Submodule.smul_mem _ z (sub_mem (hi k) (hj k))) using 1
    simp only [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_sub]
    abel

end AESIndependence.InversionColumn
