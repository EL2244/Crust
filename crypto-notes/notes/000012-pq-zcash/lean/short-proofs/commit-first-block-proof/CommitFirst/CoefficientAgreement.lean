import CommitFirst.SubfieldEmbedding
/-! cof = co. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset Polynomial Module
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.Pt SampledLists.BuiltInstances Fold
variable {φ : RingAut F} {k : ℕ} (hφ : ∀ a, φ a = a ^ 2 ^ k)
include hφ
lemma fpow (i) (a : F) : (φ ^ i) a = a ^ 2 ^ (k * i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', RingAut.mul_apply', ih, hφ, ← pow_mul, ← pow_add, mul_add, mul_one]
lemma finv {i} (h : k * i ≤ 128) (a : F) : (φ⁻¹ ^ i) a = a ^ 2 ^ (128 - k * i) :=
  (φ ^ i).injective (by rw [pow_inv_pow, fpow hφ, ← pow_mul, ← pow_add, Nat.sub_add_cancel h, pw128])
lemma cof_eq (t : Tx) : ∀ l r, k * 2 ^ l ≤ 128 → (cof t k l r).size = 2 ^ l ∧ ∀ o < 2 ^ l, (cof t k l r)[o]! = SampledLists.co φ l (fun b => t.c (r + b) 0) o
  | 0, _, _ => ⟨rfl, fun o h => by obtain rfl : o = 0 := by omega
                                   rfl⟩
  | l + 1, r, h => by
    obtain ⟨a, b⟩ := cof_eq t l (r + 1) (by rw [pow_succ, ← mul_assoc] at h; omega)
    refine ⟨by simp [cof, a]; omega, fun i hi => ?_⟩
    have e : (Fin.tail fun b : Fin (l + 1) => t.c (r + b) 0) = fun b : Fin l => t.c (r + 1 + b) 0 := funext fun b => by simp [Fin.tail, Nat.add_assoc, Nat.add_comm 1]
    rw [cof, SampledLists.co, e, getElem!_pos _ _ (by simp [a]; omega), Array.getElem_append]
    simp only [a]; split
    · rw [← getElem!_pos, b i ‹_›]
    · rw [Array.getElem_mapIdx, ← getElem!_pos, b _ (by omega), fr_pow, finv hφ ((Nat.mul_le_mul_left k (by omega)).trans h)]; rfl
end CommitFirst.ByteVerifier
