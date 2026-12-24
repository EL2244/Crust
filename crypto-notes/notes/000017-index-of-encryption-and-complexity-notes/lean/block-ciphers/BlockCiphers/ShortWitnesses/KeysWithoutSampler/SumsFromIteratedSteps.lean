import BlockCiphers.ShortWitnesses.KeysWithoutSampler.PadsWithHeaders
import BlockCiphers.ShortWitnesses.Summation.CircuitFromSolver

/-! Proves `coreH`: given pseudorandom pads, the summation step, `SolveStatementH` and polynomial bounds on the
parameters, a solver for the hint problem yields small circuits for sums of polynomials of low degree. The
polynomial is extended to a binary field, and the step, which sums out ρ variables, is iterated. -/

open scoped Classical

noncomputable section
namespace Pke.Kdm
open Finset

/-- Each two-sided coordinate is found by the solver of the planted problem. -/
theorem SolveStatementH.exists_solves {k : Sides} (h : SolveStatementH k) : ∃ c, ∀ {lam s₀ M t n s Z n₁ T : ℕ} {ε : ℝ},
    SecH lam s₀ ε M t → Notions.HintSolved n s Z → s ≤ Z → 2 ≤ n → n ^ 3 ≤ s → (n₁ + lam + t) ^ c ≤ n → T ≤ n →
    Z ^ 3 * s ^ c ≤ s₀ → Z ^ 2 * s ^ c ≤ M → Solves k lam n₁ T (Z ^ 3 * s ^ c) (1 / 16 + s ^ c * ε) := by
  obtain ⟨c, solve⟩ := h
  refine ⟨c, fun {lam s₀ M t n s Z n₁ T ε} sec hint hZ two hs hn hT hs₀ hM X sides D g circ hD hX => ?_⟩
  have : n + n + n ^ 2 ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul_right (n ^ 2) two]
  exact solve sec hint hZ X sides D g circ ((Nat.pow_le_pow_left (by omega) c).trans hn) (by omega) hs₀ hM

theorem coreH : CoreStatementH := by
  intro sides solver b
  obtain ⟨a, solve⟩ := solver.exists_solves
  refine ⟨(b + 4) * a + (b + 3) * b + 11 + a + b, ?_⟩
  generalize hc : (b + 4) * a + (b + 3) * b + 11 + a + b = c
  intro lam s₀ M t h ρ y g n s Z v ε sec step hint hZ hs hn hs₀ hM hε hh hρ hρv hg hy k T C o small deg
  obtain ⟨K⟩ := exists_binField hh
  obtain ⟨i, hi⟩ := K.exists_bit_one
  have := Nat.two_pow_pos h
  have := Nat.two_pow_pos ρ
  obtain ⟨P, degP, circ, value⟩ := exists_extension K C o (d := 2 ^ h) (by omega)
  -- y bounds the parameters, and y ^ c ≤ n bounds the sizes of the frames
  have steps : v = v / ρ * ρ + v % ρ := (Nat.div_add_mod' v ρ).symm
  have hN : 1 ≤ v / ρ := Nat.div_pos hρv hρ
  have hNy : v / ρ ≤ y := (Nat.div_le_self v ρ).trans (by omega)
  generalize v / ρ = N at hg steps hN hNy
  have h2 : 2 ≤ y := by omega
  have queries (j) (hj : j ≤ N) : g ^ j * 1 ≤ y := by
    rw [mul_one]
    rcases g.eq_zero_or_pos with rfl | pos
    exacts [(Nat.pow_le_pow_left zero_le_one j).trans (by rw [one_pow]; omega), (Nat.pow_le_pow_right pos hj).trans hg]
  obtain ⟨coords, keys, gates⟩ := frame_sizes (a := a) (b := b) (c := c) (k := k) (T := T) (h := h) (lam := lam)
    (t := t) h2 (by omega) hNy (by omega) (by omega) (by omega) (by omega) (by omega)
  have hyn : y ≤ n := (Nat.le_self_pow (by omega) _).trans hn
  -- both the size and the error of the solver are powers of s
  have hns : n < s := lt_of_lt_of_le (by simpa using Nat.pow_lt_pow_right (a := n) (by omega) (show 1 < 3 by omega)) hs
  have hs8 : 8 ≤ s := (Nat.pow_le_pow_left (show 2 ≤ n by omega) 3).trans hs
  have hsa : s ^ a ≤ s ^ c := Nat.pow_le_pow_right (by omega) (by omega)
  generalize cost : (y ^ (b + 2) + y) ^ b = w at gates
  have hw : w ≤ N * w := Nat.le_mul_of_pos_left _ hN
  obtain ⟨error, size⟩ := final_sizes (Y := Z ^ 3) (a := a) (c := c) (k := k) (lam := lam) (x := N * w) hs8
    (Nat.one_le_pow _ _ (by omega)) (by omega) (by omega) (by omega) (by omega)
  have hsM : s ^ c ≤ M := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))).trans hM
  have hS : Z ^ 3 * s ^ a + N * w ≤ s₀ :=
    (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))).trans (size.trans hs₀)
  have solves := solve sec hint hZ (by omega) hs (keys.trans hn) (gates.trans hn) (by omega)
    ((Nat.mul_le_mul_left _ hsa).trans hM)
  have found := step.iterate sec.nonneg solves cost.le (by omega)
    ((Nat.pow_le_pow_right two_pos (Nat.mod_lt v hρ).le).trans (by omega)) K N v steps (Fin k)
    (by rw [Fintype.card_fin]; omega) P degP circ _ _ _ _ (Frame.small_first lam k K) Coord.hasSides_two queries coords
    (by omega) hS (.inr ((), i)) hN
  have err : 1 / 16 + (s : ℝ) ^ a * ε + N * w * ε ≤ 1 / 4 := by
    have cast : 8 * ((s : ℝ) ^ a + N * w) ≤ s ^ c := by exact_mod_cast error
    have := mul_le_mul_of_nonneg_right cast sec.nonneg
    linarith
  refine hasCircuit_unit_iff.2 (((hasCirc_of_finds (found.mono le_rfl err)).mono size).congr fun y => ?_)
  exact (value i hi y).symm.trans (congrArg (fun z => bit i (sumOut K v P z)) (Frame.point_first K y).symm)

end Pke.Kdm
