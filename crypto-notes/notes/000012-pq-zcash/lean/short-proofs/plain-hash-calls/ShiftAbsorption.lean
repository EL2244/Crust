import ThreeTermSum
/-! In the first step the shift is absorbed by κ = 1 + x⁻¹. -/
open Finset
namespace HashRowRounds
variable {K : Type} [Field K] [Algebra (ZMod 2) K]
/-- the summand a b + c + (b + κ) p q of lane 0 on bits -/
noncomputable def lane (x : K) (A B C P Q : Bits) (n : ℕ) : K :=
  algebraMap _ K (A n) * algebraMap _ K (B n) + algebraMap _ K (C n) +
    (algebraMap _ K (B n) + (1 + x⁻¹)) * algebraMap _ K (P n) * algebraMap _ K (Q n)

theorem shift_identity {x : K} (hx : x ≠ 0) (N : ℕ) (A B C P Q : Bits) (h0 : P 0 = 0) (hN : P N = 0) :
    ∑ n ∈ range N, x ^ n * lane x A B C P Q n = ∑ n ∈ range N, x ^ n * algebraMap _ K (row A B C P Q n) := by
  let f : ℕ → K := fun n => x ^ n * x⁻¹ * (algebraMap _ K (P n) * algebraMap _ K (Q n))
  have e : ∑ n ∈ range N, f n = ∑ n ∈ range N, f (n + 1) := by
    have := (sum_range_succ f N).symm.trans (sum_range_succ' f N)
    simpa [f, h0, hN] using this
  rw [← sub_eq_zero, ← sum_sub_distrib, ← sub_eq_zero.mpr e, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [f, lane, row, map_add, map_mul, map_one, pow_succ]
  field_simp
  ring

theorem shift_iff {x : K} (hx : x ≠ 0) {N : ℕ} (hl : LinearIndependent (ZMod 2) fun n : Fin N => x ^ (n : ℕ))
    (A B C P Q : Bits) (h0 : P 0 = 0) (hN : P N = 0) :
    ∑ n ∈ range N, x ^ n * lane x A B C P Q n = 0 ↔ ∀ n < N, row A B C P Q n = 0 := by
  rw [shift_identity hx N A B C P Q h0 hN]
  constructor
  · intro h n hn
    refine Fintype.linearIndependent_iff.mp hl (fun i => row A B C P Q i) ?_ ⟨n, hn⟩
    rw [← h, ← Fin.sum_univ_eq_sum_range fun n => x ^ n * algebraMap _ K (row A B C P Q n)]
    exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  · intro h
    exact sum_eq_zero fun n hn => by rw [h n (mem_range.mp hn), map_zero, mul_zero]
end HashRowRounds
