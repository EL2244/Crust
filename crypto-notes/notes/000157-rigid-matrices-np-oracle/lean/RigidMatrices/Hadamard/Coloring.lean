import Mathlib

/-!
# Behrend's coloring

One of Behrend's sets consists of the numbers whose digits are less than half the base and lie on a given sphere.
Mathlib proves that it contains no arithmetic progression. Every number lies in a translate of such a set, which is
given by the leading bits of its digits. So we color a number by these bits and by the radius of the sphere.
-/

namespace RigidMatrices

open Behrend Finset

/-- No arithmetic progression of three terms has a single color, unless it is constant. -/
def ProgressionFree {N : ℕ} [NeZero N] (color : Fin N → ℕ) : Prop :=
  ∀ u i, color (u - i) = color u → color (u + i) = color u → i = 0

/-- A few translates of Behrend's sets cover the numbers with `n` digits in base `2 d - 1`. -/
theorem exists_translate_of_sphere {n d u : ℕ} (pos : 0 < d) (short : u < (2 * d - 1) ^ n) :
    ∃ (leading : Fin n → Fin 2) (squares : Fin ((n + 1) * d ^ 2)),
      ∃ x ∈ (sphere n d squares).image (Behrend.map (2 * d - 1)),
        u = Behrend.map (2 * d - 1) (fun i => d * leading i) + x := by
  obtain ⟨digit, value⟩ := finFunctionFinEquiv.surjective ⟨u, short⟩
  have low : (fun i => digit i % d) ∈ Behrend.box n d := mem_box.2 fun _ => Nat.mod_lt _ pos
  refine ⟨fun i => ⟨digit i / d, Nat.div_lt_of_lt_mul (by omega)⟩,
    ⟨_, (sum_sq_le_of_mem_box low).trans_lt (by gcongr <;> omega)⟩, _,
    mem_image_of_mem _ (mem_filter.2 ⟨low, rfl⟩), ?_⟩
  rw [← map_add]
  simpa [-map_add, Nat.div_add_mod] using congrArg Fin.val value.symm

/-- A progression of residues that all lie in the same half does not wrap around. -/
theorem no_wrap {N : ℕ} [NeZero N] {u i : Fin N} (left : 2 * (u - i).val < N ↔ 2 * u.val < N)
    (right : 2 * (u + i).val < N ↔ 2 * u.val < N) : (u - i).val + (u + i).val = 2 * u.val := by
  have before := (u - i).val_add_eq_ite i
  have after := u.val_add_eq_ite i
  rw [sub_add_cancel] at before
  generalize u - i = a, u + i = b at *
  split_ifs at before after <;> omega

/-- **Behrend's coloring** of the residues modulo `N ≤ 2 ^ l²` has about `2 ^ (3 l)` colors. -/
theorem exists_progressionFree (N l : ℕ) [NeZero N] (le : N ≤ 2 ^ (l * l)) :
    ∃ color : Fin N → ℕ, (∀ u, color u < 2 * (l + 1) * 2 ^ (3 * l)) ∧ ProgressionFree color := by
  have short : N ≤ (2 * 2 ^ l - 1) ^ l := le.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) l)
  choose leading squares x mem split using fun u : Fin N =>
    exists_translate_of_sphere (Nat.two_pow_pos l) (u.2.trans_le short)
  -- One more bit says in which half of the residues a number lies.
  let color (u : Fin N) := Fintype.equivFin _ (decide (2 * u.val < N), leading u, squares u)
  refine ⟨fun u => color u, fun u => (color u).2.trans_eq (by simp; ring), fun u i => ?_⟩
  simp only [color, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, decide_eq_decide]
  intro ⟨halfLeft, leadingLeft, squaresLeft⟩ ⟨halfRight, leadingRight, squaresRight⟩
  have middle := no_wrap halfLeft halfRight
  rw [split (u - i), split (u + i), split u, leadingLeft, leadingRight] at middle
  have same : x (u - i) = x u :=
    threeAPFree_image_sphere (squaresLeft ▸ mem (u - i)) (mem u) (squaresRight ▸ mem (u + i)) (by omega)
  exact sub_eq_self.1 (Fin.ext (by rw [split (u - i), split u, leadingLeft, same]))

/-- The same for `N = 2 ^ ν`, with a simpler bound. -/
theorem exists_coloring (ν : ℕ) :
    ∃ color : Fin (2 ^ ν) → ℕ, (∀ u, color u < 2 ^ (5 * (ν.sqrt + 1))) ∧ ProgressionFree color := by
  refine (exists_progressionFree (2 ^ ν) (ν.sqrt + 1) (Nat.pow_le_pow_right Nat.two_pos ν.lt_succ_sqrt.le)).imp
    fun color h => ⟨fun u => (h.1 u).trans_le ?_, h.2⟩
  calc 2 * (ν.sqrt + 1 + 1) * 2 ^ (3 * (ν.sqrt + 1)) ≤ 2 ^ (ν.sqrt + 1) * 2 ^ (ν.sqrt + 1) * 2 ^ (3 * (ν.sqrt + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) Nat.lt_two_pow_self)
    _ = 2 ^ (5 * (ν.sqrt + 1)) := by ring

end RigidMatrices
