import Shared.LinearAlgebra.Growth
import RandomShortening.LPN.HintsFromLPN
import RandomShortening.LPN.LPNFromHints

/-!
# LPN is decoding with hints

Both halves of Proposition 3.1 keep every size quasi-polynomial, so one problem has circuits of quasi-polynomial size if
and only if the other does.
-/

namespace RandomShortening

open Complexity Cryptography Filter Matrix Real Shared

variable {k k₀ L M M' T T' r : ℕ} {μ ε ε' : ℝ}

/-- A solver may ignore samples. -/
theorem SolvesLPN.mono (h : SolvesLPN k M μ T ε) (hM : M ≤ M') (hT : T ≤ T') (hε : ε' ≤ ε) : SolvesLPN k M' μ T' ε' := by
  obtain ⟨solve, size, solves⟩ := h
  have forget : IsProj fun s : Matrix (Fin M') (Fin k) F2 × Str M' =>
      (s.1.submatrix (Fin.castLE hM) id, fun i => s.2 (Fin.castLE hM i)) :=
    (Noise.isProj_matrix fun i j => Noise.isProj_entry IsProj.id.fst (Fin.castLE hM i) j).prodMk (by fun_prop)
  refine ⟨_, (size.comp_proj forget).mono hT, hε.trans (solves.trans_eq ?_)⟩
  simp only [NoisyEquations.planted, lpn, bernoulliBits, Law.iid]
  rw [← Noise.law_submatrix (Fin.castLE_injective hM) Function.injective_id,
    ← Law.pi_map_comp (fun _ => bernoulliBit μ) (Fin.castLE_injective hM)]
  rfl

theorem DecodesWithHints.mono [NeZero L] {coins : Law (Str r)} (h : DecodesWithHints coins k k₀ L μ T) (hT : T ≤ T') :
    DecodesWithHints coins k k₀ L μ T' :=
  h.imp fun _ h => ⟨h.1.mono hT, h.2⟩

/-- **The equivalence** stated after Proposition 3.1. -/
theorem quasiPolynomialEquivalence : QuasiPolynomialEquivalence := by
  refine fun μ rate => ⟨fun ⟨Q, quasi, solver⟩ => ?_, fun ⟨Q, quasi, decoder⟩ => ?_⟩
  · obtain ⟨c, reduce⟩ := hintsFromLPN
    let n (k : ℕ) := (Q k + 2 * k) * (7 * Q k)
    obtain ⟨k₀, quasi₀, huge⟩ : ∃ k₀, QuasiPolyBounded k₀ ∧ ∀ k, 2 ^ (120 * Nat.clog 2 (n k)) ^ 16 + k = k₀ k :=
      ⟨fun k => 2 ^ (120 * Nat.clog 2 (n k)) ^ 16 + k, by unfold n; fun_prop, fun _ => rfl⟩
    refine ⟨fun k => 2 * k₀ k ^ 5 + (2 * k₀ k ^ 5 + k₀ k) ^ c * Q k, by fun_prop, ?_⟩
    filter_upwards [reduce, rate, solver] with k reduce rate ⟨pos, M, hM, solver⟩
    have k₀_pos : 0 < k₀ k := huge k ▸ Nat.add_pos_left (Nat.two_pow_pos _) _
    have : NeZero (2 * k₀ k ^ 5) := ⟨(Nat.mul_pos two_pos (Nat.pow_pos k₀_pos)).ne'⟩
    have groups : ⌈7 / (1 / Q k : ℝ)⌉₊ = 7 * Q k := by
      rw [one_div, div_inv_eq_mul]
      exact_mod_cast Nat.ceil_natCast (R := ℝ) (7 * Q k)
    have enough : (2 : ℝ) ^ (120 * logb 2 (n k)) ^ 16 ≤ k₀ k := by
      refine le_trans ?_ (Nat.cast_le.2 (Nat.le.intro (huge k)))
      rw [Nat.cast_pow, ← rpow_natCast (2 : ℕ), Nat.cast_pow, Nat.cast_mul 120, Nat.cast_ofNat, Nat.cast_ofNat]
      have : 0 ≤ logb 2 (n k) := logb_nonneg one_lt_two (Nat.one_le_cast.2 (Nat.mul_pos (by omega) (by omega)))
      exact rpow_le_rpow_of_exponent_le one_le_two
        (pow_le_pow_left₀ (by linarith) (by linarith [logb_le_clog_two (n k)]) 16)
    obtain ⟨r, decoder⟩ := reduce _ rate (Q k + 2 * k) (by omega) _ pos _ (one_div_pos.2 (Nat.cast_pos.2 pos))
      (solver.mono (by omega) le_rfl le_rfl) (k₀ k) (by rwa [groups, ← Nat.cast_mul]) (2 * k₀ k ^ 5)
    exact ⟨k₀ k, _, r, this, huge k ▸ Nat.le_add_left _ _, le_rfl, Nat.le_add_right _ _, decoder.mono (Nat.le_add_left _ _)⟩
  · obtain ⟨c, reduce⟩ := lpnFromHints
    refine ⟨fun k => Q k + Q k ^ c + 10, by fun_prop, ?_⟩
    filter_upwards [reduce, rate, decoder] with k reduce rate ⟨k₀, L, r, _, le, long, short, decoder⟩
    have := Nat.pow_le_pow_left short c
    refine ⟨by omega, L, by omega, (reduce _ rate k₀ le L long _ r _ decoder).mono le_rfl (by omega) ?_⟩
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.le_add_left 10 _)

end RandomShortening
