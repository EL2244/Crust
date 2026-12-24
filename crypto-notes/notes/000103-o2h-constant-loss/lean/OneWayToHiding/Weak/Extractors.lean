import OneWayToHiding.Statements
import OneWayToHiding.Measured.Bounds
import OneWayToHiding.Weak.Scripts
import Shared.Probability.Concentration.Jensen

/-! # The two extractors that have both oracles (Lemma 14.3 and Corollary 14.5)

With ordinary measurements the run is the same for both oracles, and with none it shows her advantage. So for one of the
oracles the run must change on the way down the ladder, and then a measurement of a random strength is likely to report. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Weak
variable {a b : ℕ} {A : Attacker a b}

namespace Weak

/-- Draw a strength from `ν`, and follow the script. -/
def extractor (Z : Script a b A.Qubit) (ν : Law ℝ) : Extractor A := ⟨Ancilla Z.width, ν.map (Z.program Z.width ·)⟩

variable (Z : Script a b A.Qubit) (ν : Law ℝ)

theorem uses_extractor (p : Prices) {cost : ℕ} (cheap : Z.circuit.cost p + Z.width * (2 * p.test + 4) ≤ cost)
    (hers : ∀ m, .access m ∈ Z.circuit → .access m ∈ A.circuit) : (extractor Z ν).Uses p cost A.circuit.memory := fun P hP => by
  obtain ⟨u, -, rfl⟩ := Law.mem_support_map.1 hP
  exact ⟨Nat.cast_le.2 ((Z.cost_program _ u p).trans_le cheap), ((Z.accessesOf_program _ u).mono hers).memory_le⟩

theorem findsWithBoth_extractor (μ : Law (Setting A)) : (extractor Z ν).findsWithBoth μ = μ.ex fun s =>
    (ν.ex ((Z.run s.O₀ s.side s.S).reports · s.start) + ν.ex ((Z.run s.O₁ s.side s.S).reports · s.start)) / 2 := by
  simp only [← Z.outputs_program _ _ _ _ _ le_rfl]; rfl

end Weak

theorem weak_measurements : WeakMeasurements := by
  intro a b A d depth hd
  obtain ⟨Z, hZ⟩ := Script.exists_watches depth
  obtain ⟨ν, ladder⟩ := exists_law_bothWays (A.Qubit → Bool) hd
  let both : Script a b A.Qubit := Z ++ [.hers (.gate (gateOf (signFlip A.output)))] ++ Z.inv
  have circuit : both.circuit = A.thereAndBack := by
    simp only [both, Script.circuit_append, Script.circuit_inv, hZ.circuit]; rfl
  have width : both.width = 2 * A.circuit.queries := by
    simp only [both, Script.width_append, Script.width_inv, hZ.width, Script.width]; omega
  have run (O side S) : both.run O side S =
      Z.run O side S ++ [.apply (signFlip A.output) (isUnitary_signFlip _)] ++ (Z.run O side S).inv := by
    simp only [both, Script.run_append, Script.run_inv, Script.run, Operation.op, (isGate_signFlip _).op_gateOf]
  refine ⟨extractor both ν, fun p => ?cost, fun μ => ?loss⟩
  case cost =>
    have cheap : both.circuit.cost p + both.width * (2 * p.test + 4) ≤ 2 * A.run p 2 := by
      rw [circuit, width, A.cost_thereAndBack, Attacker.run]; nlinarith only [Nat.zero_le A.circuit.queries]
    exact_mod_cast uses_extractor both ν p cheap (circuit ▸ A.access_mem_thereAndBack)
  case loss =>
    rw [findsWithBoth_extractor, ← Law.ex_const_mul]
    refine μ.ex_mono fun s => ?_
    -- The amplitude with which the run returns unreported, the paper's f(ζ).
    let f (O : Oracle a b) (ζ : ℝ) : ℝ := (braket s.start ((both.run O s.side s.S).op ζ *ᵥ s.start)).re
    have change (O) : |f O 1 - f O 0| ≤ (2.4 + 3 / 8 * Real.logb 2 d) * ν.ex ((both.run O s.side s.S).reports · s.start) := by
      rw [← Complex.sub_re, ← braket_sub_right]
      refine (Complex.abs_re_le_norm _).trans (ladder _ _ ?_ ?_)
      · simp [run, Run.inv_append, Run.inv_inv, Run.inv, Move.inv, conjTranspose_signFlip]
      · simp only [run, Run.looks_append, Run.looks_inv, hZ.looks, Run.looks, Move.looks]; omega
    have blind : f s.O₀ 0 = f s.O₁ 0 := by
      simp only [f, run, Run.op_append, Run.op_inv,
        hZ.blind s.O₁ s.O₀ s.side s.S fun x hx => (s.agree x hx).1.trans (s.agree x hx).2.symm]
    have unmeasured : s.gap = |f s.O₁ 1 - f s.O₀ 1| / 2 := by
      have sign (O) : f O 1 =
          (braket (signFlip A.output *ᵥ A.circuit.op O s.side *ᵥ s.start) (A.circuit.op O s.side *ᵥ s.start)).re := by
        simp only [f, run, Run.op_append, Run.op_inv, Script.op_one_run, hZ.circuit, Run.op, Move.op, one_mul, ← mulVec_mulVec]
        rw [← braket_mulVec_left, re_braket_comm]
      rw [sign, sign]; exact s.gap_eq
    have triangle := abs_sub_le (f s.O₁ 1) (f s.O₁ 0) (f s.O₀ 1)
    have zero := change s.O₀
    rw [blind, abs_sub_comm] at zero
    exact unmeasured.trans_le (by linarith [change s.O₁])

theorem forwards_only : ForwardsOnly := by
  intro a b A d depth hd
  obtain ⟨Z, hZ⟩ := Script.exists_watches depth
  obtain ⟨ν, ladder⟩ := exists_law_forwards (A.Qubit → Bool) hd
  refine ⟨extractor Z ν, fun p => uses_extractor Z ν p ?cost (hZ.circuit ▸ fun _ => id), ?forwards, fun μ => ?loss⟩
  case cost => rw [hZ.circuit, hZ.width, Attacker.run]; nlinarith only [Nat.zero_le A.circuit.queries]
  case forwards =>
    intro P hP
    obtain ⟨u, -, rfl⟩ := Law.mem_support_map.1 hP
    refine Z.filter_program Z.width u hZ.circuit _ fun L hL i hi kept => ?_
    refine @of_decide_eq_true _ (_) kept ?_
    rcases mem_lookAt _ u hi with ⟨M, rfl⟩ | ⟨w, hw, ⟨t, rfl⟩ | rfl⟩
    · exact fun _ => rfl
    all_goals exact ⟨rfl, w, hZ.hers L hL w hw, fun _ => rfl⟩
  case loss =>
    have nonneg (O side S ψ) : 0 ≤ ν.ex ((Z.run O side S).reports · ψ) := ν.ex_nonneg _ (Run.reports_nonneg _ _)
    rw [findsWithBoth_extractor]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (μ.jensen_sqrt fun s _ => div_nonneg (add_nonneg (nonneg ..) (nonneg ..)) two_pos.le) (by positivity))
    rw [← Law.ex_const_mul]
    refine μ.ex_mono fun s => ?_
    have change (O) : ‖A.circuit.op O s.side *ᵥ s.start - (Z.run O s.side s.S).op 0 *ᵥ s.start‖₂ ≤
        (Real.log d / 2 + 1) * √(ν.ex ((Z.run O s.side s.S).reports · s.start)) := by
      rw [← hZ.circuit, ← Z.op_one_run O s.side s.S]
      exact (ladder _ _ (hZ.looks ..)).trans
        (mul_le_mul_of_nonneg_left (ν.jensen_sqrt fun u _ => Run.reports_nonneg _ _ u) (by positivity))
    have unit (O) := IsIsometry.isState_mulVec (A.circuit.isUnitary_op O s.side) s.start_isState
    have one := change s.O₁
    rw [← hZ.blind s.O₁ s.O₀ s.side s.S fun x hx => (s.agree x hx).1.trans (s.agree x hx).2.symm, norm₂_sub_comm] at one
    have coin := (unif Bool).jensen_sqrt fun c _ => nonneg (if c then s.O₁ else s.O₀) s.side s.S s.start
    simp only [ex_unif_bool, ite_true, Bool.false_eq_true, ite_false] at coin
    refine (abs_outcomeProb_sub_le (unit _) (unit _) _).trans ((norm₂_triangle ..).trans ((add_le_add (change _) one).trans ?_))
    linarith [mul_le_mul_of_nonneg_left coin (by positivity : 0 ≤ 2 + Real.log d)]

end OneWayToHiding
