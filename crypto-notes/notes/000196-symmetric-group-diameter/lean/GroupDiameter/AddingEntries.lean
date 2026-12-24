import GroupDiameter.TwistedTraces

/-! # Adding entries (Section 5)

Doubling the walk lets us add `j` entries to the tuples for much less than the obvious factor `n ^ j`. -/

noncomputable section

open Equiv
open Equiv.Perm (viaEmbeddingHom)
open Real (exp log)

namespace GroupDiameter

variable {n j t : ℕ} {ν : Law (Perm (Fin n))}

/-- The factor `n² (e t) ^ (t ^ (1/4))` that the new entries cost. -/
def entryCost (n t : ℕ) : ℝ := n ^ 2 * (exp 1 * t) ^ (t : ℝ) ^ (1 / 4 : ℝ)

/-- **Proposition 5.1.** `T_{t+j}(ν * ν) ≤ n² (e t) ^ (t ^ (1/4)) T_t(ν)²` for `j ≤ t log t / (16 log n)`. -/
theorem adding_entries (hν : PositiveDefinite ν) (ht : 1 ≤ t) (hj : 1 ≤ j) (hn : t + j ≤ n)
    (few : j ≤ t * log t / (16 * log n)) : fixedTuples (t + j) (ν ^ 2) ≤ entryCost n t * fixedTuples t ν ^ 2 := by
  have one_le_t : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have one_lt_n : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have log_n_pos := Real.log_pos one_lt_n
  rw [le_div_iff₀ (by positivity)] at few
  have j_small : j * 16 ≤ t := by
    have : t * log t ≤ t * log n := by gcongr; omega
    exact_mod_cast le_of_mul_le_mul_right (by linarith : j * 16 * log n ≤ t * log n) log_n_pos
  -- We permute the first `h` coordinates. Each cycle then costs a factor `θ`, which is at most `t ^ (1/4)`.
  obtain ⟨h, hh⟩ : ∃ h, h = (t + j) / 2 := ⟨_, rfl⟩
  have e : Fin h ↪ Fin (t + j) := Fin.castLEEmb (by omega)
  have h_large : (t : ℝ) ≤ 2 * h := by exact_mod_cast (by omega : t ≤ 2 * h)
  have h_small : (h + 1 : ℝ) ≤ exp 1 * t :=
    calc (h + 1 : ℝ) ≤ (1 + 1) * t := by exact_mod_cast (by omega : h + 1 ≤ (1 + 1) * t)
      _ ≤ exp 1 * t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) t.cast_nonneg
  let θ : ℝ := (n : ℝ) ^ (2 * j / h : ℝ)
  have θ_nonneg : 0 ≤ θ := Real.rpow_nonneg n.cast_nonneg _
  have θ_small : θ ≤ (t : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos (x := t) (by linarith), show θ = _ from Real.rpow_def_of_pos (by linarith) _,
      Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_right h_large (Real.log_nonneg one_le_t)]
  have square (c : ℕ) : ((n : ℝ) ^ (1 + c * j / h : ℝ)) ^ 2 = n ^ 2 * θ ^ c := by
    simp only [θ, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg, ← Real.rpow_add (zero_lt_one.trans one_lt_n)]
    congr 1; push_cast; ring
  calc fixedTuples (t + j) (ν ^ 2) ≤ (unif (Perm (Fin h))).ex fun π => twistedTrace ν (viaEmbeddingHom e π) ^ 2 :=
        fixedTuples_sq_le_ex_twistedTrace_sq hν e (by omega)
    _ ≤ (unif (Perm (Fin h))).ex fun π => ((n : ℝ) ^ (1 + π.numCycles * j / h : ℝ) * fixedTuples t ν) ^ 2 :=
        Law.ex_mono _ fun π =>
          pow_le_pow_left₀ (twistedTrace_nonneg _) (twistedTrace_le_numCycles hν hn hj (by omega) e π) 2
    _ = n ^ 2 * (unif (Perm (Fin h))).ex (θ ^ ·.numCycles) * fixedTuples t ν ^ 2 := by
        simp only [mul_pow, square, Law.ex_mul_const, Law.ex_const_mul]
    _ ≤ entryCost n t * fixedTuples t ν ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg _)
        calc (unif (Perm (Fin h))).ex (θ ^ ·.numCycles) ≤ (h + 1 : ℝ) ^ θ := by
              simpa only [Fintype.card_fin] using ex_pow_numCycles_le (α := Fin h) θ_nonneg
          _ ≤ (h + 1 : ℝ) ^ (t : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by simp) θ_small
          _ ≤ (exp 1 * t) ^ (t : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h_small (by positivity)

end GroupDiameter
