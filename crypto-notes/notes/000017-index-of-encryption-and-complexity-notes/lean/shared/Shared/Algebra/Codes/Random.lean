import Shared.Algebra.Codes.Basic
import Shared.Algebra.Codes.Volume
import Shared.Probability.Uniform

/-! # Random linear codes

A uniform matrix sends each nonzero vector to a uniform one. By a union bound, a random linear code meets the Gilbert–Varshamov
bound, whether it is the generator matrix or the parity-check matrix that is uniform. -/

open Finset Matrix

namespace LinearCode

open Code (ballVolume)

variable {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype κ]

/-- A nonzero linear form is uniform at a uniform point. -/
theorem law_dotProduct {x : κ → F} (hx : x ≠ 0) : (law fun a : κ → F => x ⬝ᵥ a) = unif F := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  exact law_of_surjective (AddMonoidHom.mk' (fun a : κ → F => x ⬝ᵥ a) (dotProduct_add x)) fun b =>
    ⟨Pi.single j ((x j)⁻¹ * b), (dotProduct_single _ _ _).trans (mul_inv_cancel_left₀ hj b)⟩

/-- The encoding of a nonzero message under a uniform generator matrix is uniform. -/
theorem law_encoding {x : κ → F} (hx : x ≠ 0) : (law fun G : Matrix κ ι F => x ᵥ* G) = unif (ι → F) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  exact law_of_surjective (AddMonoidHom.mk' (fun G : Matrix κ ι F => x ᵥ* G) fun G G' => vecMul_add G G' x) fun y =>
    ⟨of fun l i => (Pi.single j ((x j)⁻¹ * y i) : κ → F) l,
      funext fun i => (dotProduct_single x ((x j)⁻¹ * y i) j).trans (mul_inv_cancel_left₀ hj _)⟩

/-- The syndrome of a nonzero error under a uniform parity-check matrix is uniform. -/
theorem law_syndrome {e : ι → F} (he : e ≠ 0) : (law fun H : Matrix κ ι F => H *ᵥ e) = unif (κ → F) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  exact law_of_surjective (AddMonoidHom.mk' (fun H : Matrix κ ι F => H *ᵥ e) fun H H' => add_mulVec H H' e) fun s =>
    ⟨of fun j => Pi.single i (s j / e i), funext fun j => (single_dotProduct e (s j / e i) i).trans (div_mul_cancel₀ _ hi)⟩

/-- The chance that some nonzero message has its encoding in the set `B`. -/
theorem pr_exists_encoding_mem_le (B : Finset (ι → F)) :
    (unif (Matrix κ ι F)).pr (fun G => ∃ x, x ≠ 0 ∧ x ᵥ* G ∈ B) ≤
      (Fintype.card F : ℝ) ^ Fintype.card κ * (#B / (Fintype.card F : ℝ) ^ Fintype.card ι) := by
  classical
  refine (Law.pr_exists_le_card_mul_const _ (p := #B / (Fintype.card F : ℝ) ^ Fintype.card ι) fun x => ?_).trans_eq (by simp)
  by_cases hx : x = 0
  · rw [Law.pr_eq_zero _ fun _ h => h.1 hx]; positivity
  refine (Law.pr_mono _ fun _ h => h.2).trans_eq ?_
  rw [← pr_law (fun G : Matrix κ ι F => x ᵥ* G) (· ∈ B), law_encoding hx, pr_unif_mem]
  simp

/-- The chance that some nonzero word of the set `B` passes all the checks. -/
theorem pr_exists_syndrome_eq_zero_le (B : Finset (ι → F)) :
    (unif (Matrix κ ι F)).pr (fun H => ∃ e ∈ B, e ≠ 0 ∧ H *ᵥ e = 0) ≤ #B / (Fintype.card F : ℝ) ^ Fintype.card κ := by
  classical
  refine (Law.pr_exists_mem_le_card_mul _ B (p := 1 / (Fintype.card F : ℝ) ^ Fintype.card κ) fun e _ => ?_).trans_eq
    (mul_one_div _ _)
  by_cases he : e = 0
  · rw [Law.pr_eq_zero _ fun _ h => h.1 he]; positivity
  refine (Law.pr_mono _ fun _ h => h.2).trans_eq ?_
  rw [pr_eq_of_unif (law_syndrome he)]
  simp

variable [DecidableEq F]

/-- A uniform `k × n` generator matrix has full rank and distance more than `r`, except with probability `q ^ (k - n) Vol(r)`. -/
theorem pr_exists_light_encoding_le (r : ℕ) :
    (unif (Matrix κ ι F)).pr (fun G => ∃ x, x ≠ 0 ∧ hammingNorm (x ᵥ* G) ≤ r) ≤
      (Fintype.card F : ℝ) ^ Fintype.card κ *
        (ballVolume (Fintype.card F) (Fintype.card ι) r / (Fintype.card F : ℝ) ^ Fintype.card ι) := by
  classical
  rw [← Code.card_hammingNorm_le]
  exact (Law.pr_mono _ fun _ ⟨x, hx, h⟩ => ⟨x, hx, mem_filter.2 ⟨mem_univ _, h⟩⟩).trans (pr_exists_encoding_mem_le _)

/-- `m` uniform parity checks detect any `r` errors, except with probability `Vol(r) / q ^ m`. -/
theorem pr_not_distanceAtLeast_le (r : ℕ) :
    (unif (Matrix κ ι F)).pr (fun H => ¬(ofParityCheck H).DistanceAtLeast (r + 1)) ≤
      ballVolume (Fintype.card F) (Fintype.card ι) r / (Fintype.card F : ℝ) ^ Fintype.card κ := by
  classical
  rw [← Code.card_hammingNorm_le]
  refine (Law.pr_mono _ fun H hH => ?_).trans (pr_exists_syndrome_eq_zero_le _)
  by_contra hno
  exact hH (distanceAtLeast_succ_iff.2 fun e he hw => Classical.byContradiction fun h0 =>
    hno ⟨e, mem_filter.2 ⟨mem_univ _, hw⟩, h0, he⟩)

/-- The Hadamard code: a nonzero linear form is nonzero at a fraction `1 - 1 / q` of all points. -/
theorem hammingNorm_hadamard [DecidableEq κ] {x : κ → F} (hx : x ≠ 0) :
    (hammingNorm (fun a : κ → F => x ⬝ᵥ a) : ℝ) = (1 - 1 / Fintype.card F) * (Fintype.card F : ℝ) ^ Fintype.card κ := by
  have h := (unif (κ → F)).pr_not fun a => x ⬝ᵥ a = 0
  rw [pr_eq_of_unif (law_dotProduct hx), pr_unif, div_eq_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Fintype.card_fun,
    Nat.cast_pow] at h
  exact h

end LinearCode
