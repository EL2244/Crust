import Mathlib

/-!
# Behrend's sets without three-term progressions (Lemma 8.4)

A sphere contains no three points on a line, and some sphere contains many points of the cube {0, …, D - 1}ⁿ. Both facts are
in Mathlib. We keep the points as vectors modulo 2D, and have no need to write them as integers.
-/

namespace Nechiporuk.Connectivity

open Finset

variable {G : Type} [AddCommGroup G]

/-- The points `α 0`, …, `α q` are distinct, and contain no three-term arithmetic progression. -/
structure ProgressionFree (α : ℕ → G) (q : ℕ) : Prop where
  injOn : Set.InjOn α (Set.Iic q)
  threeAPFree : ThreeAPFree (α '' Set.Iic q)

theorem ProgressionFree.eq_of_midpoint {α : ℕ → G} {q i i' m : ℕ} (h : ProgressionFree α q) (hi : i ≤ q) (hi' : i' ≤ q)
    (hm : m ≤ q) (mid : α i + α i' = α m + α m) : i = m :=
  h.injOn hi hm (h.threeAPFree ⟨i, hi, rfl⟩ ⟨m, hm, rfl⟩ ⟨i', hi', rfl⟩ mid)

/-- **Lemma 8.4.** There are at least Dⁿ / (n D²) points without a progression. -/
theorem exists_progressionFree {n D q : ℕ} (pos : 0 < n * D ^ 2) (h : n * D ^ 2 * q < D ^ n) :
    ∃ α : ℕ → Fin n → ZMod (2 * D), ProgressionFree α q := by
  obtain ⟨radius, large⟩ := Behrend.exists_large_sphere n D
  have many : q < #(Behrend.sphere n D radius) :=
    Nat.cast_lt.1 (((lt_div_iff₀' (Nat.cast_pos.2 pos)).2 (by exact_mod_cast h)).trans_le large)
  obtain ⟨point⟩ : Nonempty (Fin (q + 1) ↪ Behrend.sphere n D radius) := Function.Embedding.nonempty_of_card_le (by simpa)
  let a (i : ℕ) := point (.ofNat _ i)
  let α (i : ℕ) (c : Fin n) : ZMod (2 * D) := (a i).1 c
  have small (i c) : (a i).1 c < D := Behrend.mem_box.1 (Behrend.sphere_subset_box (a i).2) c
  -- The sum of two points does not wrap around.
  have free {i i' m : ℕ} (mid : α i + α i' = α m + α m) : a i = a m :=
    Subtype.ext <| Behrend.threeAPFree_sphere (a i).2 (a m).2 (a i').2 <| funext fun c =>
      ((ZMod.natCast_eq_natCast_iff _ _ (2 * D)).1 (by simpa using congrFun mid c)).eq_of_lt_of_lt
        (two_mul D ▸ Nat.add_lt_add (small i c) (small i' c)) (two_mul D ▸ Nat.add_lt_add (small m c) (small m c))
  refine ⟨α, fun i hi m hm same => ?_, ?_⟩
  · have index : i ≡ m [MOD q + 1] := congrArg Fin.val (point.injective (free (congrArg₂ _ same same)))
    exact index.eq_of_lt_of_lt (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hm)
  · rintro _ ⟨i, -, rfl⟩ _ ⟨m, -, rfl⟩ _ ⟨i', -, rfl⟩ mid
    simp only [α, free mid]

end Nechiporuk.Connectivity
