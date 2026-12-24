import ThreeXors.ThreeObjects.MatrixAndFunction.LocalAndComposedGenerators
import Foundations.Prob.HashGiven
import Foundations.Prob.Shared
import Foundations.Prob.XorLemma

/-! # A circuit for one entry of the lookup matrix

From the proof of Theorem 17.2(a). The rows of the lookup matrix share their public indices and have independent seeds.
They are replaced by uniform strings one at a time, and meanwhile the reduction has to compute from the public indices
those entries of the other rows that the distinguisher reads. This file bounds the size of the circuit for one entry. -/

open scoped Classical

set_option synthInstance.maxSize 4096
namespace Pke.LocalGenerators

/-- For fixed seeds k, each entry of a row has a small circuit in the public indices. For each of the ν copies it
computes the pointers and function indices, makes K lookups as inner products, and applies Φ. -/
theorem localCirc_row_of_fixed_seeds {K La b n p ν c t : ℕ} {G : ComposedMap (Fin p) (Fin K) (Fin La) b n}
    (hΦ : HasCirc (fun z : V La × V K => G.Φ z.1 z.2) t) (hH : HasCirc G.pointersAndIndices c) (k : Fin ν → V b → F2) :
    LocalCirc (fun w => G.sumOfCopies w k) (ν * (t + K * (2 ^ b * 2) + c + 1)) := by
  rintro ⟨x, j⟩
  have copy (σ : V b → F2) : HasCirc (fun w => G.outputBits w σ x) (t + K * (2 ^ b * 2) + c) := by
    have index : HasCirc (fun H : (V n → Fin K → V b → F2) × (V n → V La) => H.2 x) 0 := IsProj.hasCirc (by fun_prop)
    have lookup (a : Fin K) :
        HasCirc (fun H : (V n → Fin K → V b → F2) × (V n → V La) => ∑ y, H.1 x a y * σ y) (2 ^ b * 2) :=
      (HasCirc.sum .univ fun y _ => IsProj.op (· * ·) (by fun_prop) (.const (σ y))).mono (by simp)
    refine (((hΦ.comp (index.prodMk (.pi_const lookup))).comp hH).congr fun w => ?_).mono (by simp)
    simp only [ComposedMap.outputBits, ComposedMap.pointersAndIndices, inner_indicatorVec]
  exact (HasCirc.sum .univ fun i _ => (copy (k i)).comp_proj (IsProj.apply (δ := fun _ => V p) i)).mono (by simp)

/-- Twice the size in `localCirc_row_of_fixed_seeds`, plus one, is at most 2^((c + 8)n). Here Φ is evaluated by a
branching program of size P. -/
theorem size_of_entry_le {n c K La b ν P : ℕ} (hn : 4 ≤ n) (hK : K ≤ n) (hL : La ≤ n) (hb : b ≤ n)
    (hν : ν ≤ 2 ^ n) (hP : P ≤ 2 ^ n) :
    2 * (ν * ((P + 1) ^ 2 * (La + K + 3) + K * (2 ^ b * 2) + 2 ^ (c * n) + 1)) + 1 ≤ 2 ^ ((c + 8) * n) := by
  have large : 16 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
  have seed_le : 2 ^ b ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hb
  have lookups_le : K ≤ 2 ^ n := hK.trans Nat.lt_two_pow_self.le
  have index_le : La ≤ 2 ^ n := hL.trans Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ n) ^ 8 * 2 ^ (c * n) := by monomial_bound large
    _ = 2 ^ ((c + 8) * n) := by ring

end Pke.LocalGenerators
