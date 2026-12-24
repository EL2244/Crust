import AnyHardCode.Codes.Matrices
import Shared.Algebra.Codes.Basic

/-! # A random copy is a copy -/

namespace AnyHardCode
open LinearCode

theorem exists_unmasks_of_mem_randomCopy {F : Type} [Field F] [Fintype F] {n : ℕ} {x x' : Mat F n}
    (mem : x' ∈ (randomCopy x).support) : ∃ h, Unmasks x x' h := by
  have holds {E : Mat F n → Prop} {a b} (ha : E a) (hb : b ∈ ((unif (Mat F n)).cond E).support) : E b :=
    ((Law.mem_support_cond (pr_unif_pos ⟨a, ha⟩)).1 hb).2
  have rows (b y : Mat F n) : ofGenerator (b * y) ≤ ofGenerator y := ofGenerator_le.2 fun i => mem_ofGenerator.2 ⟨b i, rfl⟩
  obtain ⟨b, hb, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨h, hh, rfl⟩ := Law.mem_support_map.1 mem
  obtain ⟨b, rfl⟩ := holds isUnit_one hb
  refine ⟨h, holds (isMask_iff.2 ⟨1, rfl⟩) hh, ?_⟩
  rw [mul_assoc]
  exact le_antisymm (by simpa only [Units.inv_mul_cancel_left] using rows ↑b⁻¹ (b * (x * h))) (rows ..)

end AnyHardCode
