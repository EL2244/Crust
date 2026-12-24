import OneWayToHiding.Statements
import OneWayToHiding.Grover.Search

/-! # Without a test the loss is almost 4dq (Proposition 12.6)

Grover's search notices one marked input among kN with advantage about 4d²/N. An extractor that has only the unmarked oracle
finds it with probability at most 1/(kN). -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Real

namespace Grover

/-- A program without tests does not know `S`, so it is right for at most one of several marked inputs. -/
theorem sum_outputs_le {a b : ℕ} {Q ι : Type} [Fintype Q] [DecidableEq Q] [Fintype ι] (O side : Oracle a b) (mark : ι ↪ Bits a)
    {P : Program a b Q} (noTest : ∀ w, .test w ∉ P) (ψ : Ket (Q → Bool)) :
    ∑ i, P.outputs O side {mark i} {mark i} ψ ≤ normSq ψ := by
  classical
  have add (T : Finset ι) : ∑ i ∈ T, P.outputs O side {mark i} {mark i} ψ ≤ P.outputs O side ∅ (mark '' T) ψ := by
    induction T using Finset.induction_on with
    | empty => exact Program.outputs_nonneg ..
    | insert i T hi ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Program.outputs_union _ _ _ (by simpa using hi),
        Finset.sum_insert hi, Program.outputs_of_no_test _ _ _ _ noTest]
      exact add_le_add le_rfl ih
  exact (add _).trans (Program.outputs_le_normSq ..)

open Filter Topology in
/-- For a large search space, the sine of a multiple of the angle is almost that multiple of its sine. -/
theorem exists_angle {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ (m : ℕ) (θ : ℝ), sin θ ^ 2 = 1 / 2 ^ m ∧ 0 < sin (c * θ) ∧ (1 - ε) * (c ^ 2 * sin θ ^ 2) ≤ sin (c * θ) ^ 2 := by
  have slope : HasDerivAt (fun x => sin (c * arcsin x)) c 0 := by
    simpa using ((hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)).const_mul c).sin
  have ratio : Tendsto (fun n : ℕ => sin (c * arcsin ((1 / 2) ^ n)) / (1 / 2) ^ n) atTop (𝓝 c) :=
    (slope.tendsto_slope_zero_right.comp (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one one_half_pos one_half_lt_one)).congr
      fun n => by simp [mul_comm]
  obtain ⟨n, pos, large⟩ := ((ratio.eventually_const_lt hc).and
    ((ratio.pow 2).eventually_const_le (mul_lt_of_lt_one_left (pow_pos hc 2) (sub_lt_self 1 hε)))).exists
  have small : (0 : ℝ) < (1 / 2) ^ n := by positivity
  refine ⟨n * 2, arcsin ((1 / 2) ^ n), ?_⟩
  rw [sin_arcsin (by linarith) (pow_le_one₀ one_half_pos.le one_half_lt_one.le)]
  refine ⟨by rw [← pow_mul, _root_.one_div_pow], (div_pos_iff_of_pos_right small).1 pos, ?_⟩
  rwa [div_pow (sin _), le_div_iff₀ (pow_pos small 2), mul_assoc] at large

end Grover

theorem test_is_needed : TestIsNeeded := by
  intro d k ε hd hk hε
  obtain ⟨m, θ, angle, pos, large⟩ := Grover.exists_angle (c := 2 * d) (by positivity) hε
  obtain ⟨mark⟩ : Nonempty (Fin k × Bits m ↪ Bits (k + m)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [pow_add] using Nat.lt_two_pow_self.le)
  obtain ⟨A, ψ, state, queries, depth, accepts⟩ := Grover.exists_attacker (fun i x => mark (i, x)) d
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let zero : Oracle (k + m) 1 := fun _ _ => false
  let setting (w : Fin k × Bits m) : Setting A :=
    ⟨⟨ψ, state, zero, zero, {mark w}⟩, zero, fun x _ => x = mark w, fun x hx => ⟨rfl, funext fun _ => decide_eq_false hx⟩⟩
  have unmarked : A.accepts ψ zero zero = 0 := by
    simpa using accepts zero zero (fun _ => false) 0 (fun x => by simp [zero]) (by simp)
  have marked (w : Fin k × Bits m) : A.accepts ψ (fun x _ => x = mark w) zero = sin (2 * d * θ) ^ 2 := by
    refine accepts _ _ (· = w.2) θ (fun x => ?_) ?_
    · by_cases h : x = w.2 <;> simp [Prod.ext_iff, h]
    · simp only [decide_eq_true_eq, outcomeProb_single, norm_uniformKet_sq, angle]; simp
  have noticed : advantage (law setting) = sin (2 * d * θ) ^ 2 := by
    simp only [advantage, ex_law, setting, unmarked, marked, zero_sub, abs_neg,
      abs_of_nonneg (sq_nonneg (sin (2 * d * θ))), Law.ex_const]
  refine ⟨_, A, law setting, queries, depth, noticed ▸ pow_pos pos 2, fun E noTest => ?_⟩
  have guess : E.finds (law setting) ≤ 1 / Fintype.card (Fin k × Bits m) := by
    rw [Extractor.finds, ex_law, ex_unif]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simp only [Extractor.outputs_eq, ← Law.ex_sum]
    exact Law.ex_le_const_support _ fun P hP =>
      (Grover.sum_outputs_le zero zero mark (noTest P hP) _).trans (state.sideBySide (isState_ket _)).le
  have nonneg : 0 ≤ E.finds (law setting) := Law.ex_nonneg _ _ fun _ => Extractor.outputs_nonneg ..
  rw [noticed]
  rcases le_total 1 ε with big | small
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) nonneg).trans (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left guess (mul_nonneg (by linarith) (by positivity))).trans (le_trans (le_of_eq ?_) large)
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [angle, show Fintype.card (Fin k × Bits m) = k * 2 ^ m by simp]
  push_cast; field_simp; ring

end OneWayToHiding
