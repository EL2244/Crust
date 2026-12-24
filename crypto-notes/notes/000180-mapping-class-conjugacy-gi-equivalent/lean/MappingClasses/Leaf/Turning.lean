import MappingClasses.Compute.Lifts
import MappingClasses.Leaf.Steady

/-!
# Computing the angle at a puncture

As in Lemma 7.5, the angle is a fraction with a small denominator. So we apply a moderately high power to an arc, count
how often the image winds around the puncture, and take the one such fraction that agrees with the count.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Leaf

/-- A fraction with denominator at most `M` between `τ / N` and `(τ + 1) / N`, if there is one. -/
def nearFraction (M N : ℕ) (τ : Binary ℤ) : Binary ℚ :=
  (((List.range M).map fun q : ℕ => Binary.mk ((((q + 1) * (τ.val + 1) / N : ℤ) : ℚ) / ((q + 1 : ℕ) : ℚ))).find?
    fun θ => (τ.val : ℚ) ≤ N * θ.val ∧ N * θ.val ≤ (τ.val : ℚ) + 1).getD ⟨0⟩

/-- Two fractions with small denominators are far apart. -/
theorem eq_of_close {k k' : ℤ} {q q' N : ℕ} (pos : 0 < q) (pos' : 0 < q') (fine : q * q' < N)
    (close : |N * (k / q - k' / q' : ℚ)| ≤ 1) : (k / q : ℚ) = k' / q' := by
  rw [div_sub_div _ _ (by positivity) (by positivity), ← mul_div_assoc, abs_div, div_le_one (by positivity)] at close
  simp only [abs_mul, Nat.abs_cast] at close
  have small : N * |k * q' - q * k'| < N := mod_cast close.trans_lt (mod_cast fine : (q * q' : ℚ) < N)
  have zero := Int.abs_lt_one_iff.1 ((mul_lt_iff_lt_one_right (by omega)).1 small)
  field_simp
  exact mod_cast sub_eq_zero.1 zero

/-- A fine enough estimate determines a fraction with a small denominator. -/
theorem nearFraction_eq {k : ℤ} {q M N : ℕ} {τ : Binary ℤ} (pos : 0 < q) (le : q ≤ M) (fine : M * M < N)
    (lo : (τ.val : ℚ) ≤ N * (k / q)) (hi : N * (k / q) ≤ (τ.val : ℚ) + 1) : (nearFraction M N τ).val = k / q := by
  unfold nearFraction
  generalize found : List.find? _ _ = o
  cases o with
  | some θ =>
    obtain ⟨q', lt, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    have test := List.find?_some found
    obtain ⟨lo', hi'⟩ := of_decide_eq_true test
    refine eq_of_close q'.succ_pos pos ((Nat.mul_le_mul (List.mem_range.1 lt) le).trans_lt fine) (abs_le.2 ?_)
    rw [mul_sub]
    constructor <;> linarith
  | none =>
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 pos
    refine absurd (decide_eq_true ?_) (List.find?_eq_none.1 found _ (List.mem_map_of_mem (List.mem_range.2 le)))
    suffices (q + 1) * (τ.val + 1) / N = k by rw [this]; exact ⟨lo, hi⟩
    have hq : (0 : ℚ) < (q + 1 : ℕ) := by positivity
    rw [← mul_div_assoc] at lo hi
    replace lo : τ.val * (q + 1) ≤ N * k := by exact_mod_cast (le_div_iff₀ hq).1 lo
    replace hi : N * k ≤ (τ.val + 1) * (q + 1) := by exact_mod_cast (div_le_iff₀ hq).1 hi
    have big : (q + 1 : ℤ) < N := by exact_mod_cast (le.trans (Nat.le_mul_self M)).trans_lt fine
    exact le_antisymm (Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul (by omega) (by linarith)))
      (Int.le_ediv_of_mul_le (by omega) (by linarith))

end Leaf

open Leaf in
/-- **The angle at a puncture can be computed.** This is the counterpart of Lemma 7.5 for a lift that fixes a cusp.
`Cutting/Screws` deduces the lemma itself. -/
theorem canFind_turning : CanFind (fun ((T, g, p) : Triangulation × Lift × Cusp) => IsLift T T g.1 ∧ g.1 p = p)
    fun (T, g, p) (θ : Binary ℚ) => T.Turns g.1 p θ.val := by
  let N (T : Triangulation) : ℕ := iterations T.size * iterations T.size + 1
  let other (p : Cusp) : Cusp := if p = ⊤ then 0 else ⊤
  refine ⟨fun (T, g, p) => nearFraction (iterations T.size) (N T)
    (canFind_wholeTurns.run (T, p, other p, (T.power g (N T)).1 (other p))), by simp only [N, other]; polytime, ?_⟩
  rintro ⟨T, g, p⟩ ⟨lift, fixed⟩
  have hg : Fixes T p g.1 := ⟨lift, fixed⟩
  obtain ⟨q, pos, le, k, turns⟩ := hg.exists_turns
  have ne : other p ≠ p := by
    simp only [other]
    split_ifs with e
    exacts [e ▸ farey_base.ne.symm, Ne.symm e]
  obtain ⟨lo, hi⟩ := canFind_wholeTurns.spec (T, p, other p, (g.1 ^ N T) (other p))
    ⟨ne, zpow_natCast g.1 _ ▸ (hg.zpow _).apply_ne ne⟩
  have count := turns.translates _ ne (N T)
  dsimp only
  rwa [lift.power_eq, Subgroup.coe_pow, nearFraction_eq (k := k) pos le (Nat.lt_succ_self _)
    (not_lt.1 fun h => lo ((count _).2 h)) (not_lt.1 fun h => hi.asymm ((count _).1 (by exact_mod_cast h)))]

end MappingClasses
