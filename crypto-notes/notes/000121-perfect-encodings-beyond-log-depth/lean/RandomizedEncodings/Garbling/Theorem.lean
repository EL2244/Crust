import RandomizedEncodings.Statements
import RandomizedEncodings.Labels.Statements
import RandomizedEncodings.Garbling.FreshPairs
import RandomizedEncodings.Garbling.Bits
import Shared.LinearAlgebra.Logb

/-! # From the steps to Theorem 1.1 and Corollary 1.2

One encoding serves for both. It is the one of the corollary, whose decoder turns out to be as shallow as the theorem
asks. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Filter Finset

/-- All that the theorem and the corollary claim about an encoding. -/
structure RandomizedEncoding.IsGarbling {ℓ k : ℕ} (E : RandomizedEncoding ℓ k) (f : Str ℓ → Str k) (size : ℕ)
    (depth : ℝ) : Prop where
  perfect : E.IsPerfect f
  decomposable : E.IsDecomposable
  degree : E.HasDegree 3
  locality : E.HasLocality 4
  encoder : HasSizeDepth E.encoder size depth
  decoder : HasSizeDepth E.decoder size depth
  simulator : HasSizeDepth E.simulator size depth

/-- The encoding of a circuit of size `2 ^ u`. -/
theorem FewSteps.exists_garbling_two_pow (steps : FewSteps) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0 : ℝ), ∃ C : ℕ, ∀ᶠ u : ℕ in atTop, ∀ (ℓ k : ℕ) (f : Str ℓ → Str k),
      HasSizeDepth f (2 ^ u) ((u : ℝ) ^ (1 + c)) →
        ∃ E : RandomizedEncoding ℓ k, E.IsGarbling f ((2 ^ u) ^ C) (100 * (u : ℝ) ^ (1 + δ)) := by
  obtain ⟨c, hc, -, C, steps⟩ := steps (min δ 1) (lt_min hδ one_pos)
  refine ⟨c, hc, C + 73, ?_⟩
  filter_upwards [steps, eventually_ge_atTop 3] with u steps hu ℓ k f hf
  obtain ⟨r, S, ρ, hr, few, top, bottom, steps, rate⟩ := steps ℓ k f hf
  have hℓ : ℓ ≤ 2 ^ u := by simpa using hf.1
  have hk : k ≤ 2 ^ u := by simpa using hf.2.1
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast (by omega : 1 ≤ u)
  have large : 8 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos hu
  have size : (∏ i ∈ range r, 4 * ρ i) * (6 * 8 ^ (11 * (u + 3))) * (k + 2 ^ (C * u)) ≤ (2 ^ u) ^ (C + 72) := by
    have hru : r ≤ u := mod_cast few.trans (Real.rpow_le_self_of_one_le hu' (min_le_right δ 1))
    have doubling : 4 ^ r ≤ (2 ^ u) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_right (by omega) hru
    have formulas : 8 ^ (11 * (u + 3)) ≤ (2 ^ u) ^ 66 := by
      rw [show 8 = 2 ^ 3 from rfl, ← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
    have padded : k + 2 ^ (C * u) ≤ (2 ^ u) ^ 2 * (2 ^ u) ^ C := by
      have : 1 ≤ (2 ^ u) ^ C := Nat.one_le_pow _ _ (by omega)
      rw [mul_comm C, pow_mul]
      calc _ ≤ (2 ^ u + 1) * (2 ^ u) ^ C := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
    rw [prod_mul_distrib, prod_const, card_range]
    calc _ ≤ (2 ^ u) ^ 2 * 2 ^ u * (2 ^ u * (2 ^ u) ^ 66) * ((2 ^ u) ^ 2 * (2 ^ u) ^ C) := by gcongr; omega
      _ = _ := by generalize 2 ^ u = M; ring
  have depth : 2 * (11 * (u + 3)) + r * (u + 2) ≤ ⌊100 * (u : ℝ) ^ (1 + δ)⌋₊ := by
    refine (by nlinarith : _ ≤ 100 * (u * r)).trans (Nat.le_floor ?_)
    rw [Real.rpow_add (by linarith), Real.rpow_one]
    push_cast
    gcongr
    exact few.trans (Real.rpow_le_rpow_of_exponent_le hu' (min_le_left δ 1))
  obtain ⟨E, perfect, decomposable, degree, locality, coins, length, encoder, simulator, decoder⟩ :=
    ((localLabels_of_steps hℓ bottom steps (Option (Fin k)) k (outputBit f) (fun x i => (x none, x (some i)))
      (fun i => top ▸ Set.mem_range_self i) ⟨fun _ => .coord none, fun i => .coord (some i)⟩).mono
        size depth).exists_randomizedEncoding
  have inputs : 2 ^ u ≤ (2 ^ u) ^ (C + 72) := Nat.le_self_pow (by omega) _
  have room : (2 ^ u) ^ (C + 72) * 8 ≤ (2 ^ u) ^ (C + 73) := Nat.mul_le_mul_left _ large
  generalize (2 ^ u) ^ (C + 72) = N at *
  generalize (2 ^ u) ^ (C + 73) = N' at *
  exact ⟨E, perfect, decomposable, degree, locality,
    ⟨by simp; omega, by simp; omega, encoder.mono (by omega) (by omega)⟩,
    ⟨by simp; omega, by simp; omega, decoder.mono (by omega) le_rfl⟩,
    ⟨by simp; omega, by simp; omega, simulator.mono (by omega) (by omega)⟩⟩

/-- The encoding of a circuit of size `n ^ a`: take `u = Θ(log n)`. -/
theorem FewSteps.exists_garbling (steps : FewSteps) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ a : ℕ, ∃ C : ℕ, ∀ n ≥ 2, ∀ (ℓ k : ℕ) (f : Str ℓ → Str k), Shallow (1 + c) a n f →
      ∃ E : RandomizedEncoding ℓ k, E.IsGarbling f (n ^ C) (C * Real.logb 2 n ^ (1 + δ)) := by
  obtain ⟨c, hc, C, h⟩ := steps.exists_garbling_two_pow hδ
  obtain ⟨u₀, h⟩ := eventually_atTop.1 h
  refine ⟨c, hc, fun a => ?_⟩
  obtain ⟨A, haA, huA, hA⟩ : ∃ A, a ≤ A ∧ u₀ ≤ A ∧ 1 ≤ A := ⟨a + u₀ + 1, by omega⟩
  obtain ⟨C', hC'⟩ := exists_nat_ge (100 * (2 * A : ℝ) ^ (1 + δ))
  refine ⟨2 * A * C + C', fun n hn ℓ k f hf => ?_⟩
  -- `L` is `log n`, rounded up.
  obtain ⟨L, hL, hnL, hLn, above, below⟩ : ∃ L : ℕ, 1 ≤ L ∧ n ≤ 2 ^ L ∧ 2 ^ L ≤ n ^ 2 ∧
      Real.logb 2 n ≤ L ∧ L ≤ 2 * Real.logb 2 n := by
    have one_le : 1 ≤ Real.logb 2 n := Real.one_le_logb one_lt_two (mod_cast hn)
    exact ⟨Nat.clog 2 n, Nat.clog_pos one_lt_two hn, Nat.le_pow_clog one_lt_two n,
      (Nat.pow_clog_lt_mul one_lt_two (by omega)).le.trans (by nlinarith), Real.logb_le_clog_two n,
      by linarith [Real.clog_two_lt_logb_add_one n]⟩
  have log_nonneg : 0 ≤ Real.logb 2 n := by linarith [L.cast_nonneg (α := ℝ)]
  have size_in : n ^ a ≤ 2 ^ (A * L) := by
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_right (by omega) haA).trans (Nat.pow_le_pow_left hnL A)
  have depth_in : a * Real.logb 2 n ^ (1 + c) ≤ ((A * L : ℕ) : ℝ) ^ (1 + c) := by
    rw [Nat.cast_mul, Real.mul_rpow A.cast_nonneg L.cast_nonneg]
    gcongr
    exact (Nat.cast_le.2 haA).trans (Real.self_le_rpow_of_one_le (mod_cast hA) (by linarith))
  have size_out : (2 ^ (A * L)) ^ C ≤ n ^ (2 * A * C + C') :=
    calc _ = (2 ^ L) ^ (A * C) := by ring
      _ ≤ (n ^ 2) ^ (A * C) := Nat.pow_le_pow_left hLn _
      _ ≤ _ := by rw [← pow_mul, ← mul_assoc]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have depth_out : 100 * ((A * L : ℕ) : ℝ) ^ (1 + δ) ≤ (2 * A * C + C' : ℕ) * Real.logb 2 n ^ (1 + δ) :=
    calc _ ≤ 100 * (A * (2 * Real.logb 2 n)) ^ (1 + δ) := by push_cast; gcongr
      _ = 100 * (2 * A : ℝ) ^ (1 + δ) * Real.logb 2 n ^ (1 + δ) := by
        rw [mul_assoc 100, ← Real.mul_rpow (by positivity) log_nonneg, mul_assoc 2, mul_left_comm 2]
      _ ≤ _ := by gcongr ?_ * _; exact hC'.trans (Nat.cast_le.2 (by omega))
  obtain ⟨E, hE⟩ := h (A * L) (huA.trans (Nat.le_mul_of_pos_right _ hL)) ℓ k f (HasSizeDepth.relax hf size_in depth_in)
  exact ⟨E, hE.perfect, hE.decomposable, hE.degree, hE.locality, hE.encoder.relax size_out depth_out,
    hE.decoder.relax size_out depth_out, hE.simulator.relax size_out depth_out⟩

end RandomizedEncodings
