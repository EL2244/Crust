import NoQuantumKEM.Walk.Alternation
import NoQuantumKEM.Walk.Measure
import NoQuantumKEM.Walk.Rounds
import NoQuantumKEM.Walk.Threshold

/-!
# Moves from approximate measurements

Step 4 of the paper's proof, within one move. Eve's measurements are unreliable on the eigenvectors that lie very close
to the threshold. But a move in equilibrium starts from a projection, and exact measurements keep its unnormalized
state below the identity. So each of those few eigenvectors has a weight of at most one, and does little harm.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder

variable {W : Register} {M M' : YesNo W} {P P' ρ : Op W} {d e e' : ℝ} {R : ℕ}

/-! ## The states that occur during a move -/

/-- An unnormalized state with a weight of at most one on each vector, and of at most `d` in total. -/
structure IsSpread (d : ℝ) (ρ : Op W) : Prop where
  isEffect : IsEffect ρ
  trace_le : ρ.trace.re ≤ d

/-- Measure, and ignore the outcome. -/
theorem IsSpread.sum_measuring (h : IsSpread d ρ) (hP : IsStarProjection P) : IsSpread d (∑ b, measuring P b ρ) := by
  have channel := (isInstrument_measuring hP).isChannel_sum
  have unital : ∑ b, measuring P b 1 = 1 := by
    simp only [measuring, mul_one, (isProjection_side hP _).mul_self, sum_side]
  have below := channel.hasKraus.posSemidef h.isEffect.le_one
  rw [channel.hasKraus.map_sub, unital] at below
  exact ⟨⟨channel.hasKraus.posSemidef h.isEffect.posSemidef, below⟩, (channel.trace_eq ρ).symm ▸ h.trace_le⟩

/-- Measure, and keep the part that fails. -/
theorem IsSpread.measuring_false (h : IsSpread d ρ) (hP : IsStarProjection P) : IsSpread d (measuring P false ρ) := by
  have positive (b : Bool) := ((isInstrument_measuring hP).hasKraus b).posSemidef h.isEffect.posSemidef
  obtain ⟨⟨-, below⟩, total⟩ := h.sum_measuring hP
  rw [Fintype.sum_bool] at below total
  rw [trace_add, Complex.add_re] at total
  refine ⟨⟨positive false, ?_⟩, by linarith [re_trace_nonneg (positive true)]⟩
  simpa only [sub_add_eq_sub_sub_swap, sub_add_cancel] using below.add (positive true)

/-! ## The errors add up -/

/-- On such states, `M` is within `e` of measuring `P`. -/
structure Approximates (M : YesNo W) (P : Op W) (d e : ℝ) : Prop where
  isInstrument : IsInstrument M
  isProjection : IsStarProjection P
  error_le : ∀ ρ, IsSpread d ρ →
    traceDist (M true ρ) (measuring P true ρ) + traceDist (M false ρ) (measuring P false ρ) ≤ e

theorem Approximates.step (h : Approximates M P d e) (hρ : IsSpread d ρ) (σ : Op W) :
    traceDist (M true σ) (measuring P true ρ) + traceDist (M false σ) (measuring P false ρ) ≤ traceDist σ ρ + e :=
  (traceDist_outcomes_le h.isInstrument σ ρ _ _).trans (add_le_add le_rfl (h.error_le ρ hρ))

theorem traceDist_repair_le (h : Approximates M P d e) (h' : Approximates M' P' d e') (R : ℕ) (hρ : IsSpread d ρ)
    (σ : Op W) :
    traceDist (repair M M' R σ) (repair (measuring P) (measuring P') R ρ) ≤ traceDist σ ρ + R * (e + e') := by
  induction R generalizing ρ σ with
  | zero => simp [repair]
  | succ R ih =>
    have failed := hρ.measuring_false h.isProjection
    have rest := ih (failed.sum_measuring h'.isProjection) (∑ b, M' b (M false σ))
    have ignored := (traceDist_sum_le univ (M' · (M false σ)) (measuring P' · (measuring P false ρ))).trans_eq
      (Fintype.sum_bool _)
    rw [repair, repair, Nat.cast_succ]
    refine (traceDist_add_add_le ..).trans ?_
    linarith [h.step hρ σ, h'.step failed (M false σ)]

/-- The error of a move is that of its `2 R + 1` measurements, plus the probability that the repair fails. -/
theorem moveError_move_le (h : Approximates M P P.trace.re e) (h' : Approximates M' P' P.trace.re e') (hR : 1 ≤ R) :
    moveError (move M M' R) P P' ≤ e' + R * (e + e') + P.trace.re / (2 * R) := by
  have start : IsSpread P.trace.re P := ⟨isEffect_of_isProjection h.isProjection, le_rfl⟩
  have first : traceDist (move M M' R true P) (P' * P * P') + _ ≤ e' := h'.error_le P start
  have rest : traceDist (move M M' R false P) (move (measuring P) (measuring P') R false P) ≤ _ :=
    traceDist_repair_le h h' R (start.measuring_false h'.isProjection) (M' false P)
  rw [moveError]
  linarith [traceDist_move_le h.isProjection h'.isProjection hR,
    traceDist_triangle (move M M' R false P) (move (measuring P) (measuring P') R false P) (P - P * P' * P)]

/-- If few eigenvalues are within `ζ` of the threshold, then the measurement of Lemma 7.5 gives accurate moves. -/
theorem IsTest.nonempty_moves {X Y : Register} [AddCommGroup Y] {V : (X → Y) → Op W} {n r : ℕ} {t ζ m : ℝ}
    (test : IsTest V n) (hR : 1 ≤ R) (hζ : 0 < ζ) (sharp : Real.exp (-(2 * r * ζ ^ 2)) ≤ 1 / m)
    (few : meanDim V (t - ζ) - meanDim V (t + ζ) ≤ meanDim V t / m) :
    Nonempty (Moves (fun G => working t (V G)) ((2 * R + 1) * (4 * n * r))
      ((8 * (2 * R + 1) / m + 1 / (2 * R)) * meanDim V t)) := by
  have hV (G : X → Y) := (test.isEffect G).posSemidef.isHermitian
  obtain ⟨Φ, queries, accurate⟩ := test.exists_measurement t hζ r
  let M (G : X → Y) : YesNo W := fun b ρ => branch (Φ G ρ) b
  have costs : InstrumentCosts M (4 * n * r) := ⟨Φ, queries, fun _ _ _ => rfl⟩
  have approximates (G G' : X → Y) : Approximates (M G') (working t (V G')) (workingDim t (V G))
      (4 * (1 / m * workingDim t (V G) + (workingDim (t - ζ) (V G') - workingDim (t + ζ) (V G')))) := by
    refine ⟨costs.isInstrument G', isProjection_working (hV G') t, fun ρ hρ => ?_⟩
    have far := mul_le_mul sharp hρ.trace_le (re_trace_nonneg hρ.isEffect.posSemidef) ((Real.exp_pos _).le.trans sharp)
    calc _ = measurementError (Φ G') (working t (V G')) ρ / 2 := (add_div ..).symm
      _ ≤ _ := by linarith [accurate G' ρ hρ.isEffect]
  refine ⟨fun G G' => move (M G) (M G') R,
    fun G G' => isInstrument_move (costs.isInstrument G) (costs.isInstrument G') R,
    fun invented B B' _ _ => costs_move (costs.splice B invented) (costs.splice B' invented) R, fun μ uniform => ?_⟩
  have before (s : ℝ) : μ.ex (fun G => workingDim s (V G.1)) = meanDim V s :=
    congrArg (·.ex fun G => workingDim s (V G)) uniform.1
  have after (s : ℝ) : μ.ex (fun G => workingDim s (V G.2)) = meanDim V s :=
    congrArg (·.ex fun G => workingDim s (V G)) uniform.2
  refine (μ.ex_mono fun G => moveError_move_le (approximates G.1 G.1) (approximates G.1 G.2) hR).trans ?_
  simp only [← workingDim.eq_1, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_div_const, before, after]
  linear_combination (4 * (2 * R + 1)) * few

end NoQuantumKEM
